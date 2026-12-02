#!/usr/bin/env bash
# Build, verify, preview, and deploy the Lean4Lean Proof Atlas to Cloudflare Pages.
#
# Usage:
#   bash scripts/deploy-site.sh                         # build, verify & deploy to Cloudflare Pages
#   bash scripts/deploy-site.sh --build-only            # build & verify into build/site without deploying
#   bash scripts/deploy-site.sh --serve [PORT]          # build, verify & serve locally (default port 8788)
#   bash scripts/deploy-site.sh --project NAME --branch main
#
# Environment variables (for deployment):
#   CLOUDFLARE_ACCOUNT_ID     (required)
#   CLOUDFLARE_ACCOUNT_TOKEN  or CLOUDFLARE_API_TOKEN (required; needs Cloudflare Pages:Edit)
#   CF_PAGES_PROJECT          (optional; default: lean4lean-rocq-hol)

set -euo pipefail

ROOT="$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd -P)"
cd "$ROOT"

PROJECT_NAME="${CF_PAGES_PROJECT:-lean4lean-rocq-hol}"
OUT_DIR="$ROOT/build/site"
GIT_REF=""
BRANCH=""
MODE="deploy"
SERVE_PORT="8788"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --build-only)
      MODE="build"
      shift
      ;;
    --serve)
      MODE="serve"
      if [[ $# -ge 2 && "$2" =~ ^[0-9]+$ ]]; then
        SERVE_PORT="$2"
        shift 2
      else
        shift
      fi
      ;;
    --project)
      PROJECT_NAME="$2"
      shift 2
      ;;
    --branch)
      BRANCH="$2"
      shift 2
      ;;
    --git-ref)
      GIT_REF="$2"
      shift 2
      ;;
    --out)
      OUT_DIR="$2"
      shift 2
      ;;
    -h|--help)
      sed -n '2,15p' "$0"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

COMMIT_SHA="$(git rev-parse HEAD 2>/dev/null || echo main)"
if [[ -z "$GIT_REF" ]]; then
  GIT_REF="$COMMIT_SHA"
fi
if [[ -z "$BRANCH" ]]; then
  BRANCH="$(git rev-parse --abbrev-ref HEAD 2>/dev/null || echo main)"
fi

echo "==> Building Proof Atlas into ${OUT_DIR} (git-ref=${GIT_REF:0:12})"
python3 scripts/build_site.py --out "$OUT_DIR" --git-ref "$GIT_REF"

echo "==> Verifying built site & all GitHub source line anchors"
python3 scripts/verify_site.py --site "$OUT_DIR"

if [[ "$MODE" == "build" ]]; then
  echo "==> Build-only complete: ${OUT_DIR}"
  exit 0
fi

if [[ "$MODE" == "serve" ]]; then
  echo "==> Serving ${OUT_DIR} at http://127.0.0.1:${SERVE_PORT}/ (Ctrl-C to stop)"
  exec python3 -m http.server "$SERVE_PORT" --directory "$OUT_DIR" --bind 127.0.0.1
fi

# Deployment mode
CF_TOKEN="${CLOUDFLARE_API_TOKEN:-${CLOUDFLARE_ACCOUNT_TOKEN:-}}"
CF_ACCOUNT="${CLOUDFLARE_ACCOUNT_ID:-}"

if [[ -z "$CF_ACCOUNT" || -z "$CF_TOKEN" ]]; then
  echo "ERROR: Missing Cloudflare credentials." >&2
  echo "Set CLOUDFLARE_ACCOUNT_ID and CLOUDFLARE_ACCOUNT_TOKEN (or CLOUDFLARE_API_TOKEN)." >&2
  exit 1
fi

export CLOUDFLARE_API_TOKEN="$CF_TOKEN"
export CLOUDFLARE_ACCOUNT_ID="$CF_ACCOUNT"

echo "==> Checking Cloudflare Pages project '${PROJECT_NAME}'"
HTTP_STATUS="$(
  curl -sS -o /tmp/cf_pages_check.json -w '%{http_code}' \
    -H "Authorization: Bearer ${CLOUDFLARE_API_TOKEN}" \
    -H "Content-Type: application/json" \
    "https://api.cloudflare.com/client/v4/accounts/${CLOUDFLARE_ACCOUNT_ID}/pages/projects/${PROJECT_NAME}"
)"

if [[ "$HTTP_STATUS" == "404" ]]; then
  echo "==> Creating Cloudflare Pages project '${PROJECT_NAME}' (production_branch=main)"
  CREATE_STATUS="$(
    curl -sS -o /tmp/cf_pages_create.json -w '%{http_code}' \
      -X POST \
      -H "Authorization: Bearer ${CLOUDFLARE_API_TOKEN}" \
      -H "Content-Type: application/json" \
      --data "{\"name\":\"${PROJECT_NAME}\",\"production_branch\":\"main\"}" \
      "https://api.cloudflare.com/client/v4/accounts/${CLOUDFLARE_ACCOUNT_ID}/pages/projects"
  )"
  if [[ "$CREATE_STATUS" != "200" && "$CREATE_STATUS" != "201" ]]; then
    echo "ERROR: Failed to create Cloudflare Pages project (HTTP ${CREATE_STATUS})." >&2
    cat /tmp/cf_pages_create.json >&2
    echo >&2
    echo "Ensure your API token has 'Account -> Cloudflare Pages -> Edit' permission." >&2
    rm -f /tmp/cf_pages_check.json /tmp/cf_pages_create.json
    exit 1
  fi
  rm -f /tmp/cf_pages_create.json
elif [[ "$HTTP_STATUS" != "200" ]]; then
  echo "ERROR: Cloudflare API check failed (HTTP ${HTTP_STATUS})." >&2
  cat /tmp/cf_pages_check.json >&2
  echo >&2
  echo "Verify CLOUDFLARE_ACCOUNT_ID and token permissions (Account -> Cloudflare Pages -> Edit)." >&2
  rm -f /tmp/cf_pages_check.json
  exit 1
fi
rm -f /tmp/cf_pages_check.json

echo "==> Deploying ${OUT_DIR} to Cloudflare Pages (${PROJECT_NAME}, branch=${BRANCH})"
npx --yes wrangler@4 pages deploy "$OUT_DIR" \
  --project-name="$PROJECT_NAME" \
  --branch="$BRANCH" \
  --commit-hash="$COMMIT_SHA" \
  --commit-dirty=false
