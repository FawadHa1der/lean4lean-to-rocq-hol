/* ==========================================================================
   Lean4Lean in Rocq & HOL Light — Interactive Proof Atlas SPA
   Zero external runtime dependencies · 100% source-indexed from repo files
   ========================================================================== */

(() => {
  "use strict";

  const state = {
    atlas: null,
    symbolIndex: null,
    symbolIndexPromise: null,
    view: "overview",
    lens: "both", // 'both' | 'rocq' | 'hol'
    treeId: "file-soundness",
    treeMode: "formal", // 'simple' | 'formal'
    collapsedNodes: new Set(),
    dagMode: "blueprint", // 'blueprint' | 'rocq' | 'hol'
    dagLayerFilter: "all",
    dagSelectedId: null,
    dagTransform: { x: 24, y: 20, k: 0.95 },
    catalogTab: "parity", // 'parity' | 'modules' | 'search'
    moduleFilterProver: "all",
    moduleFilterCat: "all",
    moduleSearch: "",
    moduleSort: "lines",
    expandedModules: new Set(),
    symbolQuery: "",
    symbolProver: "all",
    symbolKind: "theorems", // 'all' | 'theorems' | 'defs'
    bugFilter: "",
    searchModalScope: "all",
  };

  // ---------- Safe Utilities ----------

  function esc(str) {
    if (str == null) return "";
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;")
      .replace(/'/g, "&#39;");
  }

  function formatProse(text) {
    // Safely render inline `code` spans and light $math$ typography in prose
    const safe = esc(text);
    return safe
      .replace(/`([^`]+)`/g, '<code class="inline-code">$1</code>')
      .replace(/\\varphi/g, "φ")
      .replace(/\$([^$]+)\$/g, "<em>$1</em>");
  }

  function fmtNum(n) {
    return Number(n || 0).toLocaleString("en-US");
  }

  function ghSymbolUrl(file, l1, l2) {
    const meta = state.atlas.meta;
    const base = `${meta.repo_url}/blob/${meta.git_ref}/${file}`;
    if (!l1) return base;
    return l2 && l2 > l1 ? `${base}#L${l1}-L${l2}` : `${base}#L${l1}`;
  }

  function highlightFormal(code, prover) {
    let s = esc(code || "");
    if (prover === "rocq") {
      s = s.replace(/(\(\*[\s\S]*?\*\))/g, '<span class="syn-comment">$1</span>');
      s = s.replace(
        /\b(Theorem|Lemma|Corollary|Definition|Fixpoint|Inductive|Record|Proposition|Fact|Proof|Qed|Defined|forall|exists|match|with|end|let|in|fun|if|then|else|Prop|Type|Set|bool|nat|list)\b/g,
        '<span class="syn-kw">$1</span>'
      );
      s = s.replace(
        /\b(VEnvSound|VEnvWF|VCtxWF|VIsDefEq|VIsDefEqU|VIsDefEqStrong|VHasType|VHasTypeStratified|VIsType|VTrExprS|VTrExpr|VTrTyping|VTrCtx|VTrProj|VLCtx|HasPrimitives|DefEqInjectivity|FullMethodsSound|VDecl|VInductDeclWF|Accept|Reject|Decline)\b/g,
        '<span class="syn-type">$1</span>'
      );
    } else {
      s = s.replace(/(\(\*[\s\S]*?\*\))/g, '<span class="syn-comment">$1</span>');
      s = s.replace(
        /\b(let|in|prove|new_definition|new_recursive_definition|new_inductive_definition|define_type|match|with|fun|if|then|else|SOME|NONE|CONS|APPEND|ALL|MEM|LENGTH|SND)\b/g,
        '<span class="syn-kw">$1</span>'
      );
      s = s.replace(
        /\b(l4_[a-zA-Z0-9_]+|L4[A-Za-z0-9_]+)\b/g,
        '<span class="syn-type">$1</span>'
      );
    }
    return s;
  }

  function copyText(text, btn) {
    navigator.clipboard?.writeText(text).then(() => {
      if (!btn) return;
      const prev = btn.textContent;
      btn.textContent = "Copied";
      setTimeout(() => {
        btn.textContent = prev;
      }, 1500);
    });
  }

  async function ensureSymbolIndex() {
    if (state.symbolIndex) return state.symbolIndex;
    if (!state.symbolIndexPromise) {
      state.symbolIndexPromise = fetch("./data/theorems_index.json")
        .then((r) => {
          if (!r.ok) throw new Error(`HTTP ${r.status}`);
          return r.json();
        })
        .then((data) => {
          state.symbolIndex = data;
          return data;
        });
    }
    return state.symbolIndexPromise;
  }

  // ---------- Theme & Prover Lens ----------

  function initTheme() {
    const saved = localStorage.getItem("atlas-theme");
    const prefersDark = window.matchMedia?.("(prefers-color-scheme: dark)").matches;
    const theme = saved || (prefersDark ? "dark" : "light");
    document.documentElement.setAttribute("data-theme", theme);
  }

  function toggleTheme() {
    const cur = document.documentElement.getAttribute("data-theme");
    const next = cur === "dark" ? "light" : "dark";
    document.documentElement.setAttribute("data-theme", next);
    localStorage.setItem("atlas-theme", next);
  }

  function setLens(lens) {
    state.lens = lens;
    document.querySelectorAll(".lens-btn").forEach((b) => {
      b.classList.toggle("is-active", b.dataset.lens === lens);
    });
    renderCurrentView();
  }

  // ---------- Routing ----------

  function navigate(view, param = "") {
    const hash = param ? `#${view}/${param}` : `#${view}`;
    if (window.location.hash !== hash) {
      window.location.hash = hash;
    } else {
      applyRouteFromHash();
    }
  }

  function applyRouteFromHash() {
    const raw = (window.location.hash || "#overview").replace(/^#/, "");
    const parts = raw.split("/").filter(Boolean);
    const view = ["overview", "trees", "graph", "catalog", "audit"].includes(parts[0])
      ? parts[0]
      : "overview";
    state.view = view;

    if (view === "trees" && parts[1]) {
      const exists = state.atlas.derivation_trees.some((t) => t.id === parts[1]);
      if (exists) state.treeId = parts[1];
    } else if (view === "graph" && parts[1] && ["blueprint", "rocq", "hol"].includes(parts[1])) {
      state.dagMode = parts[1];
    } else if (view === "catalog" && parts[1] && ["parity", "modules", "search"].includes(parts[1])) {
      state.catalogTab = parts[1];
    }

    document.querySelectorAll(".nav-tab").forEach((btn) => {
      btn.classList.toggle("is-active", btn.dataset.view === view);
    });
    document.querySelectorAll(".view-section").forEach((sec) => {
      sec.hidden = sec.id !== `view-${view}`;
    });

    renderCurrentView();
    window.scrollTo({ top: 0, behavior: "instant" });
  }

  function renderCurrentView() {
    if (!state.atlas) return;
    if (state.view === "overview") renderOverview();
    else if (state.view === "trees") renderTrees();
    else if (state.view === "graph") renderGraph();
    else if (state.view === "catalog") renderCatalog();
    else if (state.view === "audit") renderAudit();
  }

  // ---------- Formal Code Card Helper ----------

  function renderCodeAnchorCard(anchor, prover) {
    if (!anchor) return "";
    const isRocq = prover === "rocq";
    const label = isRocq ? "Rocq 9.2.0" : "HOL Light 3.1.0";
    const badgeCls = isRocq ? "badge-rocq" : "badge-hol";
    const linkCls = isRocq ? "gh-link gh-link-rocq" : "gh-link";
    const lineSpan = anchor.sig_end_line > anchor.start_line
      ? `L${anchor.start_line}–L${anchor.sig_end_line}`
      : `L${anchor.start_line}`;

    return `
      <div class="code-panel">
        <div class="code-panel-head">
          <div class="code-panel-meta">
            <span class="badge ${badgeCls}">${label}</span>
            <span class="code-panel-file" title="${esc(anchor.file)}">${esc(anchor.file)}:${lineSpan}</span>
          </div>
          <div class="code-panel-actions">
            <a class="${linkCls}" href="${esc(anchor.url)}" target="_blank" rel="noopener noreferrer">
              View Source ↗
            </a>
            ${anchor.proof_url && anchor.proof_url !== anchor.url
              ? `<a class="gh-link" href="${esc(anchor.proof_url)}" target="_blank" rel="noopener noreferrer">Full Proof ↗</a>`
              : ""}
          </div>
        </div>
        <pre class="code-pre"><code>${highlightFormal(anchor.signature, prover)}</code></pre>
      </div>
    `;
  }

  // ==========================================================================
  // VIEW 1: BIG PICTURE (OVERVIEW)
  // ==========================================================================

  function renderOverview() {
    const el = document.getElementById("view-overview");
    const { meta, metrics, layers, derivation_trees, cross_verification_findings, arena } = state.atlas;

    const showRocq = state.lens !== "hol";
    const showHol = state.lens !== "rocq";

    el.innerHTML = `
      <div class="hero">
        <div>
          <div class="hero-kicker">Zero-Axiom Independent Kernel Verification</div>
          <h1>Two independent machine-checked proofs of the Lean 4 kernel.</h1>
          <p class="hero-thesis">
            This interactive atlas documents the complete formalization of Mario Carneiro's
            <a href="${esc(meta.upstream_url)}" target="_blank" rel="noopener noreferrer"><code>digama0/lean4lean</code></a>
            inside <strong>Rocq ${esc(meta.toolchains.rocq)}</strong> and <strong>HOL Light ${esc(meta.toolchains.hol_light)}</strong>
            — spanning executable 13-constructor Lean 4.33/4.36 kernels, the full declarative <code class="inline-code">Theory/</code> metatheory
            with vacuity-free <code class="inline-code">DefEqInjectivity</code> preservation, and end-to-end <code class="inline-code">Verify/</code> soundness proofs
            including the extracted production <code class="inline-code">CachedChecker.v</code> binary. Start with the 4-layer architecture below,
            or drill down to any theorem's exact source lines on GitHub.
          </p>
          <div class="hero-actions">
            <button type="button" class="btn btn-primary" id="hero-open-trees">Explore Proof Derivation Trees →</button>
            <button type="button" class="btn" id="hero-open-dag">Open Interactive Proof DAG</button>
            <button type="button" class="btn" id="hero-open-audit">Inspect Trust Audit &amp; Arena</button>
          </div>
        </div>

        <aside class="hero-ledger" aria-label="Measured verification ledger">
          <div class="hero-ledger-head">
            <span>VERIFICATION LEDGER</span>
            <a href="${esc(meta.repo_url)}/commit/${esc(meta.git_ref)}" target="_blank" rel="noopener noreferrer">commit ${esc(meta.git_ref_short)} ↗</a>
          </div>
          <div class="ledger-rows">
            <div class="ledger-row">
              <div class="ledger-label">
                <strong>Rocq 9.2.0 Port</strong>
                <small>${fmtNum(metrics.rocq.lines)} lines · ${fmtNum(metrics.rocq.theorems)} theorems · * Axioms: &lt;none&gt;</small>
              </div>
              <div class="ledger-value rocq">${metrics.rocq.modules} / ${metrics.rocq.modules} .vo</div>
            </div>
            <div class="ledger-row">
              <div class="ledger-label">
                <strong>HOL Light 3.1.0 (v3)</strong>
                <small>${fmtNum(metrics.hol.lines)} lines · ${fmtNum(metrics.hol.session3_theorems || metrics.hol.verify_theorems)} Session-3 thms · AXIOMS=3 (0 added)</small>
              </div>
              <div class="ledger-value hol">${metrics.hol.modules} / ${metrics.hol.modules} .ml</div>
            </div>
            <div class="ledger-row">
              <div class="ledger-label">
                <strong>Live Lean 4.36.0 Kernel Arena</strong>
                <small>40/40 bad/bugs rejected · 141/141 tutorial · 0 wrong verdicts</small>
              </div>
              <div class="ledger-value verified">${arena.rocq_live.passed} / ${arena.rocq_live.total_cases} PASS</div>
            </div>
            <div class="ledger-row">
              <div class="ledger-label">
                <strong>HOL v3 Theorem-Producing Cases</strong>
                <small>${metrics.hol.entry_cases}/${metrics.hol.entry_cases} in-prover entries · ${arena.hol_v3_live.passed}/${arena.hol_v3_live.total_smoke} live Arena smoke</small>
              </div>
              <div class="ledger-value verified">0 wrong · 0 timeouts</div>
            </div>
            <div class="ledger-row">
              <div class="ledger-label">
                <strong>Indexed Formal Symbols</strong>
                <small>Every theorem &amp; definition linked to exact GitHub lines</small>
              </div>
              <div class="ledger-value">${fmtNum(metrics.total_indexed_symbols)}</div>
            </div>
          </div>
        </aside>
      </div>

      <section class="architecture-block" aria-labelledby="arch-heading">
        <div class="section-header">
          <span class="section-eyebrow">Big Picture · 4-Layer Architecture</span>
          <h2 class="section-title" id="arch-heading">How the proof connects executable code to foundational logic</h2>
          <p class="section-lead">
            Every layer below has a distinct mathematical job. Click any layer to drill directly into its formal derivation tree or audit evidence.
          </p>
        </div>

        <div class="layer-stack">
          ${layers
            .map(
              (l) => `
            <article class="layer-card" data-target-view="${esc(l.target_view)}" data-target-param="${esc(l.target_param)}" tabindex="0" role="button">
              <div class="layer-num">${esc(l.num)}</div>
              <div class="layer-body">
                <h3>${esc(l.title)}</h3>
                <div class="layer-subtitle">${esc(l.subtitle)}</div>
                <p class="layer-plain">${formatProse(l.plain)}</p>
                <div class="layer-provers" style="${!showRocq || !showHol ? "grid-template-columns: 1fr;" : ""}">
                  ${showRocq ? `<div class="layer-prover-box rocq"><strong>Rocq 9.2.0</strong>${formatProse(l.rocq_summary)}</div>` : ""}
                  ${showHol ? `<div class="layer-prover-box hol"><strong>HOL Light 3.1.0</strong>${formatProse(l.hol_summary)}</div>` : ""}
                </div>
              </div>
              <div class="layer-cta">
                <span class="btn btn-sm">Drill down →</span>
              </div>
            </article>
          `
            )
            .join("")}
        </div>
      </section>

      <hr class="divider" />

      <section aria-labelledby="journeys-heading">
        <div class="section-header">
          <span class="section-eyebrow">Goal-Directed Walkthroughs</span>
          <h2 class="section-title" id="journeys-heading">Six flagship proof chains — start from a question, expand to source lines</h2>
          <p class="section-lead">
            Instead of reading ${fmtNum(metrics.total_verified_lines)} lines top-to-bottom, pick any core guarantee below to inspect how the conclusion reduces step-by-step to verified lemmas and definitions.
          </p>
        </div>
        <div class="journeys-grid">
          ${derivation_trees
            .map(
              (t) => `
            <button type="button" class="journey-card" data-tree="${esc(t.id)}">
              <div>
                <span class="badge ${t.layer === "Verify" ? "badge-verified" : "badge-hol"}">${esc(t.badge)}</span>
                <h3>${formatProse(t.title)}</h3>
                <p>${formatProse(t.question)}</p>
              </div>
              <div class="journey-foot">
                <span>Open derivation tree</span>
                <span>→</span>
              </div>
            </button>
          `
            )
            .join("")}
        </div>
      </section>

      <hr class="divider" />

      <section aria-labelledby="cross-heading">
        <div class="section-header">
          <span class="section-eyebrow">Why Dual Independent Formalization Matters</span>
          <h2 class="section-title" id="cross-heading">Real specification &amp; kernel defects caught by cross-verifying Rocq, HOL Light, and Live Arena</h2>
          <p class="section-lead">
            Formalizing the exact same Lean 4 kernel in Intensional Type Theory (Rocq) and Classical Higher-Order Logic (HOL Light) — then testing against ${arena.rocq_live.total_cases} live Lean 4.36.0 Arena exports — exposed genuine bugs and vacuity hazards that single-prover or paper-only reviews miss.
          </p>
        </div>
        <div class="findings-grid">
          ${cross_verification_findings
            .map(
              (f) => `
            <article class="finding-card">
              <span class="badge badge-verified">${esc(f.prover)}</span>
              <h3>${formatProse(f.title)}</h3>
              <p>${formatProse(f.detail)}</p>
              <a class="gh-link" href="${esc(f.url)}" target="_blank" rel="noopener noreferrer">Inspect fix on GitHub ↗</a>
            </article>
          `
            )
            .join("")}
        </div>
      </section>
    `;

    el.querySelector("#hero-open-trees")?.addEventListener("click", () => navigate("trees", "file-soundness"));
    el.querySelector("#hero-open-dag")?.addEventListener("click", () => navigate("graph", "blueprint"));
    el.querySelector("#hero-open-audit")?.addEventListener("click", () => navigate("audit"));

    el.querySelectorAll(".layer-card").forEach((card) => {
      const go = () => navigate(card.dataset.targetView, card.dataset.targetParam);
      card.addEventListener("click", go);
      card.addEventListener("keydown", (e) => {
        if (e.key === "Enter" || e.key === " ") {
          e.preventDefault();
          go();
        }
      });
    });

    el.querySelectorAll(".journey-card").forEach((btn) => {
      btn.addEventListener("click", () => navigate("trees", btn.dataset.tree));
    });
  }

  // ==========================================================================
  // VIEW 2: GOAL-DIRECTED PROOF DERIVATION TREES
  // ==========================================================================

  function collectNodeIds(node, out = []) {
    out.push(node.id);
    (node.children || []).forEach((c) => collectNodeIds(c, out));
    return out;
  }

  function renderTreeBranch(node, depth) {
    const children = node.children || [];
    const hasChildren = children.length > 0;
    const isCollapsed = state.collapsedNodes.has(node.id);
    const showFormal = state.treeMode === "formal";
    const showRocq = state.lens !== "hol";
    const showHol = state.lens !== "rocq";
    const singleCol = !(showRocq && showHol);

    const roleBadgeCls =
      node.role === "Conclusion"
        ? "badge-verified"
        : node.role === "Scope Condition"
        ? "badge-scope"
        : node.role === "Cross-Tree Link"
        ? "badge-hol"
        : "";

    return `
      <div class="tree-branch" data-node-id="${esc(node.id)}">
        <article class="tree-node-card ${depth === 0 ? "is-root" : ""}">
          <div class="tree-node-head">
            <div class="tree-node-main">
              <div class="tree-node-meta">
                <span class="badge ${roleBadgeCls}">${esc(node.role)}</span>
                ${node.rocq && showRocq ? `<span class="badge badge-rocq">${esc(node.rocq.module)}.${esc(node.rocq.name)}</span>` : ""}
                ${node.hol && showHol ? `<span class="badge badge-hol">${esc(node.hol.name)}</span>` : ""}
              </div>
              <h3 class="tree-node-title">${formatProse(node.title)}</h3>
              <p class="tree-node-plain">${formatProse(node.plain)}</p>
              <p class="tree-node-why"><strong>Why this step matters:</strong> ${formatProse(node.why)}</p>
            </div>
            <div class="tree-node-actions">
              <button type="button" class="btn btn-sm tree-inspect-btn" data-inspect-node="${esc(node.id)}" title="Open full source inspector">Inspect</button>
              ${hasChildren
                ? `<button type="button" class="tree-toggle-btn" data-toggle-node="${esc(node.id)}" aria-expanded="${!isCollapsed}">
                     ${isCollapsed ? `▸ Expand (${children.length})` : `▾ Collapse (${children.length})`}
                   </button>`
                : ""}
            </div>
          </div>

          ${showFormal
            ? `<div class="tree-node-formal ${singleCol ? "single-col" : ""}">
                 ${showRocq ? renderCodeAnchorCard(node.rocq, "rocq") : ""}
                 ${showHol ? renderCodeAnchorCard(node.hol, "hol") : ""}
               </div>`
            : ""}

          <div class="tree-node-foot">
            <div style="display:flex; flex-wrap:wrap; gap:8px; align-items:center;">
              <span class="badge badge-verified">0 axioms · machine-checked</span>
              ${node.upstream ? `<a class="file-pill" href="${esc(node.upstream)}" target="_blank" rel="noopener noreferrer">Upstream digama0/lean4lean ↗</a>` : ""}
            </div>
            <div style="display:flex; flex-wrap:wrap; gap:8px; align-items:center;">
              ${!showFormal && node.rocq && showRocq ? `<a class="gh-link gh-link-rocq" href="${esc(node.rocq.url)}" target="_blank" rel="noopener noreferrer">Rocq L${node.rocq.start_line} ↗</a>` : ""}
              ${!showFormal && node.hol && showHol ? `<a class="gh-link" href="${esc(node.hol.url)}" target="_blank" rel="noopener noreferrer">HOL L${node.hol.start_line} ↗</a>` : ""}
              ${node.link_tree ? `<button type="button" class="btn btn-sm tree-jump-btn" data-jump-tree="${esc(node.link_tree)}">Drill into sub-tree →</button>` : ""}
            </div>
          </div>
        </article>

        ${hasChildren && !isCollapsed
          ? `<div class="tree-children">
               ${children.map((c) => renderTreeBranch(c, depth + 1)).join("")}
             </div>`
          : ""}
      </div>
    `;
  }

  function findTreeNodeById(node, id) {
    if (node.id === id) return node;
    for (const c of node.children || []) {
      const hit = findTreeNodeById(c, id);
      if (hit) return hit;
    }
    return null;
  }

  function renderTrees() {
    const el = document.getElementById("view-trees");
    const trees = state.atlas.derivation_trees;
    const active = trees.find((t) => t.id === state.treeId) || trees[0];
    state.treeId = active.id;

    el.innerHTML = `
      <div class="section-header">
        <span class="section-eyebrow">Goal-Directed Backward-Chaining Blueprint</span>
        <h2 class="section-title">How each headline theorem is derived — branch by branch</h2>
        <p class="section-lead">
          Each tree starts at the headline guarantee and expands downward into the exact lemmas, inductions, invariants, and definitions that establish it in both Rocq and HOL Light. Toggle between <strong>Simple Big Picture</strong> and <strong>Formal Signatures</strong> at any time.
        </p>
      </div>

      <div class="trees-layout">
        <aside class="trees-sidebar" aria-label="Select proof derivation chain">
          ${trees
            .map(
              (t, idx) => `
            <button type="button" class="tree-selector-btn ${t.id === active.id ? "is-active" : ""}" data-select-tree="${esc(t.id)}">
              <span class="badge ${t.layer === "Verify" ? "badge-verified" : "badge-hol"}">0${idx + 1} · ${esc(t.layer)}</span>
              <span class="tree-selector-title">${esc(t.short_title)}</span>
            </button>
          `
            )
            .join("")}
        </aside>

        <div class="tree-workspace">
          <div class="tree-header-card">
            <span class="badge ${active.layer === "Verify" ? "badge-verified" : "badge-hol"}">${esc(active.badge)}</span>
            <h2>${formatProse(active.title)}</h2>
            <p class="tree-question">${formatProse(active.question)}</p>
            <p class="tree-big-picture">${formatProse(active.big_picture)}</p>
            <div class="scope-callout">
              <strong>Verified Scope &amp; Transparency:</strong> ${formatProse(active.scope_note)}
            </div>
          </div>

          <div class="tree-toolbar">
            <div class="tree-toolbar-group">
              <div class="mode-toggle" role="group" aria-label="Detail density">
                <button type="button" id="tree-mode-simple" class="${state.treeMode === "simple" ? "is-active" : ""}">Simple View (Plain English)</button>
                <button type="button" id="tree-mode-formal" class="${state.treeMode === "formal" ? "is-active" : ""}">Detailed Formal View (Signatures)</button>
              </div>
            </div>
            <div class="tree-toolbar-group">
              <button type="button" class="btn btn-sm" id="tree-expand-all">Expand All</button>
              <button type="button" class="btn btn-sm" id="tree-collapse-deep">Collapse to Top Level</button>
            </div>
          </div>

          <div class="tree-root-container">
            ${renderTreeBranch(active.root, 0)}
          </div>
        </div>
      </div>
    `;

    el.querySelectorAll("[data-select-tree]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.treeId = btn.dataset.selectTree;
        state.collapsedNodes.clear();
        navigate("trees", state.treeId);
      });
    });

    el.querySelector("#tree-mode-simple")?.addEventListener("click", () => {
      state.treeMode = "simple";
      renderTrees();
    });

    el.querySelector("#tree-mode-formal")?.addEventListener("click", () => {
      state.treeMode = "formal";
      renderTrees();
    });

    el.querySelector("#tree-expand-all")?.addEventListener("click", () => {
      state.collapsedNodes.clear();
      renderTrees();
    });

    el.querySelector("#tree-collapse-deep")?.addEventListener("click", () => {
      state.collapsedNodes.clear();
      (active.root.children || []).forEach((c) => {
        collectNodeIds(c).forEach((id) => state.collapsedNodes.add(id));
      });
      renderTrees();
    });

    el.querySelectorAll("[data-toggle-node]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const id = btn.dataset.toggleNode;
        if (state.collapsedNodes.has(id)) state.collapsedNodes.delete(id);
        else state.collapsedNodes.add(id);
        renderTrees();
      });
    });

    el.querySelectorAll("[data-jump-tree]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.collapsedNodes.clear();
        navigate("trees", btn.dataset.jumpTree);
      });
    });

    el.querySelectorAll("[data-inspect-node]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const node = findTreeNodeById(active.root, btn.dataset.inspectNode);
        if (node) openTreeNodeDrawer(node, active);
      });
    });
  }

  // ==========================================================================
  // VIEW 3: INTERACTIVE LAYERED PROOF DEPENDENCY DAG
  // ==========================================================================

  function computeTopologicalColumns(nodes, edges) {
    const inDeg = new Map();
    const adj = new Map();
    nodes.forEach((n) => {
      inDeg.set(n.id, 0);
      adj.set(n.id, []);
    });
    edges.forEach((e) => {
      if (adj.has(e.from) && inDeg.has(e.to)) {
        adj.get(e.from).push(e.to);
        inDeg.set(e.to, inDeg.get(e.to) + 1);
      }
    });

    const depth = new Map();
    const q = [];
    nodes.forEach((n) => {
      if (inDeg.get(n.id) === 0) {
        depth.set(n.id, 0);
        q.push(n.id);
      }
    });

    let head = 0;
    while (head < q.length) {
      const u = q[head++];
      const du = depth.get(u) || 0;
      for (const v of adj.get(u) || []) {
        depth.set(v, Math.max(depth.get(v) || 0, du + 1));
        inDeg.set(v, inDeg.get(v) - 1);
        if (inDeg.get(v) === 0) q.push(v);
      }
    }
    nodes.forEach((n) => {
      if (!depth.has(n.id)) depth.set(n.id, 0);
    });
    return depth;
  }

  function layerStyle(layer) {
    const map = {
      "Executable Kernel": { fill: "var(--rocq-soft)", stroke: "var(--rocq-border)", accent: "var(--rocq)" },
      "Theory": { fill: "var(--hol-soft)", stroke: "var(--hol-border)", accent: "var(--hol)" },
      "Verify": { fill: "var(--verified-soft)", stroke: "var(--verified-border)", accent: "var(--verified)" },
      "Runtime & Cache": { fill: "var(--scope-soft)", stroke: "var(--scope-border)", accent: "var(--scope)" },
      "Runtime & Refinement": { fill: "var(--scope-soft)", stroke: "var(--scope-border)", accent: "var(--scope)" },
      "Runtime & Compute": { fill: "var(--scope-soft)", stroke: "var(--scope-border)", accent: "var(--scope)" },
      "Audit & Benchmarks": { fill: "var(--verified-soft)", stroke: "var(--verified)", accent: "var(--verified)" },
    };
    return map[layer] || { fill: "var(--surface)", stroke: "var(--border-strong)", accent: "var(--ink)" };
  }

  function renderGraph() {
    const el = document.getElementById("view-graph");
    const mode = state.dagMode;

    let rawNodes = [];
    let rawEdges = [];
    let colLabels = [];

    if (mode === "blueprint") {
      const bp = state.atlas.blueprint_dag;
      rawNodes = bp.nodes.map((n) => ({
        ...n,
        label: n.short,
        category: n.layer,
        col: n.col,
      }));
      rawEdges = bp.edges;
      colLabels = bp.columns.map((c) => c.label);
    } else if (mode === "rocq") {
      const g = state.atlas.rocq_core_graph;
      const depths = computeTopologicalColumns(g.nodes, g.edges);
      const maxCol = Math.min(8, Math.max(...depths.values(), 1));
      const scale = Math.max(...depths.values(), 1);
      rawNodes = g.nodes.map((n) => ({
        ...n,
        col: scale > maxCol ? Math.round(((depths.get(n.id) || 0) / scale) * maxCol) : depths.get(n.id) || 0,
      }));
      rawEdges = g.edges;
      for (let i = 0; i <= Math.max(...rawNodes.map((n) => n.col), 0); i++) {
        colLabels.push(`Depth ${i}`);
      }
    } else {
      const g = state.atlas.hol_core_graph;
      const depths = computeTopologicalColumns(g.nodes, g.edges);
      const maxCol = Math.min(8, Math.max(...depths.values(), 1));
      const scale = Math.max(...depths.values(), 1);
      rawNodes = g.nodes.map((n) => ({
        ...n,
        col: scale > maxCol ? Math.round(((depths.get(n.id) || 0) / scale) * maxCol) : depths.get(n.id) || 0,
      }));
      rawEdges = g.edges;
      for (let i = 0; i <= Math.max(...rawNodes.map((n) => n.col), 0); i++) {
        colLabels.push(`Depth ${i}`);
      }
    }

    // Apply layer filter
    const visibleNodes = state.dagLayerFilter === "all"
      ? rawNodes
      : rawNodes.filter((n) => n.category.toLowerCase().includes(state.dagLayerFilter));
    const visibleIds = new Set(visibleNodes.map((n) => n.id));
    const visibleEdges = rawEdges.filter((e) => visibleIds.has(e.from) && visibleIds.has(e.to));

    // Layout coordinates
    const nodeW = mode === "blueprint" ? 196 : 168;
    const nodeH = mode === "blueprint" ? 66 : 46;
    const colGap = mode === "blueprint" ? 250 : 214;
    const rowGap = mode === "blueprint" ? 96 : 60;

    const byCol = new Map();
    visibleNodes.forEach((n) => {
      if (!byCol.has(n.col)) byCol.set(n.col, []);
      byCol.get(n.col).push(n);
    });

    const colsSorted = [...byCol.keys()].sort((a, b) => a - b);
    const colIndexMap = new Map(colsSorted.map((c, idx) => [c, idx]));
    const pos = new Map();
    let maxY = 0;
    colsSorted.forEach((c) => {
      const list = byCol.get(c);
      list.sort((a, b) => a.category.localeCompare(b.category) || a.label.localeCompare(b.label));
      const ci = colIndexMap.get(c);
      list.forEach((n, rowIdx) => {
        const x = ci * colGap + 24;
        const y = rowIdx * rowGap + 56;
        pos.set(n.id, { x, y });
        if (y + nodeH > maxY) maxY = y + nodeH;
      });
    });

    // Adjacency for transitive ancestor/descendant highlighting
    const parents = new Map();
    const children = new Map();
    visibleNodes.forEach((n) => {
      parents.set(n.id, []);
      children.set(n.id, []);
    });
    visibleEdges.forEach((e) => {
      parents.get(e.to)?.push(e.from);
      children.get(e.from)?.push(e.to);
    });

    function transitiveSet(startId, adjMap) {
      const visited = new Set();
      const stack = [startId];
      while (stack.length) {
        const cur = stack.pop();
        for (const nxt of adjMap.get(cur) || []) {
          if (!visited.has(nxt)) {
            visited.add(nxt);
            stack.push(nxt);
          }
        }
      }
      return visited;
    }

    const sel = state.dagSelectedId && visibleIds.has(state.dagSelectedId) ? state.dagSelectedId : null;
    const ancSet = sel ? transitiveSet(sel, parents) : new Set();
    const descSet = sel ? transitiveSet(sel, children) : new Set();

    const edgesSvg = visibleEdges
      .map((e) => {
        const p1 = pos.get(e.from);
        const p2 = pos.get(e.to);
        if (!p1 || !p2) return "";
        const x1 = p1.x + nodeW;
        const y1 = p1.y + nodeH / 2;
        const x2 = p2.x;
        const y2 = p2.y + nodeH / 2;
        const dx = Math.max(40, Math.abs(x2 - x1) * 0.48);
        const d = `M ${x1} ${y1} C ${x1 + dx} ${y1}, ${x2 - dx} ${y2}, ${x2} ${y2}`;

        let cls = "dag-edge";
        if (sel) {
          const isAncEdge = (e.to === sel || ancSet.has(e.to)) && ancSet.has(e.from);
          const isDescEdge = (e.from === sel || descSet.has(e.from)) && descSet.has(e.to);
          if (isAncEdge) cls += " is-ancestor";
          else if (isDescEdge) cls += " is-descendant";
          else cls += " is-dim";
        }
        return `<path class="${cls}" d="${d}" />`;
      })
      .join("");

    const nodesSvg = visibleNodes
      .map((n) => {
        const p = pos.get(n.id);
        const st = layerStyle(n.category);
        let cls = "dag-node";
        if (sel) {
          if (n.id === sel) cls += " is-selected";
          else if (!ancSet.has(n.id) && !descSet.has(n.id)) cls += " is-dim";
        }
        const subText =
          mode === "blueprint"
            ? `${n.category}`
            : `${fmtNum(n.lines)}L · ${n.theorems} thms`;
        const truncLabel = n.label.length > 23 ? n.label.slice(0, 21) + "…" : n.label;

        return `
          <g class="${cls}" data-dag-node="${esc(n.id)}" transform="translate(${p.x}, ${p.y})" tabindex="0" role="button" aria-label="${esc(n.label)}">
            <rect class="dag-node-rect" width="${nodeW}" height="${nodeH}" fill="${st.fill}" stroke="${n.id === sel ? st.accent : st.stroke}" />
            <rect width="4" height="${nodeH - 12}" x="0" y="6" rx="2" fill="${st.accent}" />
            <text class="dag-node-title" x="14" y="${mode === "blueprint" ? 27 : 20}">${esc(truncLabel)}</text>
            <text class="dag-node-sub" x="14" y="${mode === "blueprint" ? 46 : 36}">${esc(subText)}</text>
          </g>
        `;
      })
      .join("");

    const colHeadersSvg = colsSorted
      .map((c) => {
        const ci = colIndexMap.get(c);
        const label = colLabels[c] || `Stage ${c}`;
        return `<text class="dag-col-label" x="${ci * colGap + 26}" y="28">${esc(label)}</text>`;
      })
      .join("");

    el.innerHTML = `
      <div class="section-header">
        <span class="section-eyebrow">Interactive Dependency Graph (DAG)</span>
        <h2 class="section-title">How proofs depend on each other across all four layers</h2>
        <p class="section-lead">
          Unlike a plain tree, formal proofs form a <strong>directed acyclic graph</strong> with shared foundational lemmas.
          Click any node to highlight all transitive dependencies (<span style="color:var(--verified);font-weight:600">green = premises</span>,
          <span style="color:var(--hol);font-weight:600">blue = dependents</span>) and inspect its exact Rocq &amp; HOL Light source lines.
        </p>
      </div>

      <div class="dag-controls">
        <div class="dag-toolbar-left">
          <div class="mode-toggle" role="group" aria-label="Graph view mode">
            <button type="button" data-dag-mode="blueprint" class="${mode === "blueprint" ? "is-active" : ""}">Conceptual Blueprint (19 Units)</button>
            <button type="button" data-dag-mode="rocq" class="${mode === "rocq" ? "is-active" : ""}">Rocq Imports (${state.atlas.rocq_core_graph.nodes.length} Core .v)</button>
            <button type="button" data-dag-mode="hol" class="${mode === "hol" ? "is-active" : ""}">HOL v3 Dependencies (${state.atlas.hol_core_graph.nodes.length} Core .ml)</button>
          </div>
          <select class="select-input" id="dag-layer-filter" aria-label="Filter graph by layer">
            <option value="all" ${state.dagLayerFilter === "all" ? "selected" : ""}>All Layers (${rawNodes.length})</option>
            <option value="executable" ${state.dagLayerFilter === "executable" ? "selected" : ""}>Executable Kernel</option>
            <option value="theory" ${state.dagLayerFilter === "theory" ? "selected" : ""}>Declarative Theory/</option>
            <option value="verify" ${state.dagLayerFilter === "verify" ? "selected" : ""}>Verify/ Soundness</option>
            <option value="runtime" ${state.dagLayerFilter === "runtime" ? "selected" : ""}>Runtime &amp; Cache</option>
          </select>
        </div>
        <div class="dag-toolbar-right">
          <button type="button" class="btn btn-sm" id="dag-zoom-in" title="Zoom in">+</button>
          <button type="button" class="btn btn-sm" id="dag-zoom-out" title="Zoom out">−</button>
          <button type="button" class="btn btn-sm" id="dag-reset">Fit View</button>
          ${sel ? `<button type="button" class="btn btn-sm" id="dag-clear-sel">Clear Highlight</button>` : ""}
        </div>
      </div>

      <div class="dag-legend">
        <span class="legend-item"><span class="legend-swatch" style="background:var(--rocq-soft);border-color:var(--rocq)"></span>Executable Kernel</span>
        <span class="legend-item"><span class="legend-swatch" style="background:var(--hol-soft);border-color:var(--hol)"></span>Declarative Theory/</span>
        <span class="legend-item"><span class="legend-swatch" style="background:var(--verified-soft);border-color:var(--verified)"></span>Verify/ Soundness</span>
        <span class="legend-item"><span class="legend-swatch" style="background:var(--scope-soft);border-color:var(--scope)"></span>Runtime / Cache / Fuel</span>
        <span class="legend-item" style="margin-left:auto;">${visibleNodes.length} nodes · ${visibleEdges.length} edges</span>
      </div>

      <div class="dag-stage ${mode !== "blueprint" ? "is-dense" : ""}" id="dag-stage">
        <svg class="dag-svg" id="dag-svg" aria-label="Proof dependency graph">
          <g id="dag-viewport" transform="translate(${state.dagTransform.x}, ${state.dagTransform.y}) scale(${state.dagTransform.k})">
            ${colHeadersSvg}
            ${edgesSvg}
            ${nodesSvg}
          </g>
        </svg>
        <div class="dag-hint">Drag canvas to pan · Click node to inspect source &amp; highlight dependency cone</div>
      </div>
    `;

    // Bind controls
    el.querySelectorAll("[data-dag-mode]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.dagMode = btn.dataset.dagMode;
        state.dagSelectedId = null;
        state.dagLayerFilter = "all";
        state.dagTransform = state.dagMode === "blueprint"
          ? { x: 18, y: 18, k: 0.78 }
          : { x: 18, y: 18, k: 0.62 };
        renderGraph();
      });
    });

    el.querySelector("#dag-layer-filter")?.addEventListener("change", (e) => {
      state.dagLayerFilter = e.target.value;
      renderGraph();
    });

    const viewport = el.querySelector("#dag-viewport");
    const stage = el.querySelector("#dag-stage");
    function applyTx() {
      if (viewport) {
        viewport.setAttribute(
          "transform",
          `translate(${state.dagTransform.x}, ${state.dagTransform.y}) scale(${state.dagTransform.k})`
        );
      }
    }

    el.querySelector("#dag-zoom-in")?.addEventListener("click", () => {
      state.dagTransform.k = Math.min(2.2, +(state.dagTransform.k * 1.18).toFixed(3));
      applyTx();
    });
    el.querySelector("#dag-zoom-out")?.addEventListener("click", () => {
      state.dagTransform.k = Math.max(0.28, +(state.dagTransform.k / 1.18).toFixed(3));
      applyTx();
    });
    el.querySelector("#dag-reset")?.addEventListener("click", () => {
      const stageW = stage?.clientWidth || 1100;
      const totalW = Math.max(1, colsSorted.length) * colGap + 40;
      const fitK = Math.min(1.0, Math.max(0.35, (stageW - 32) / totalW));
      state.dagTransform = { x: 16, y: 16, k: +fitK.toFixed(3) };
      applyTx();
    });
    el.querySelector("#dag-clear-sel")?.addEventListener("click", () => {
      state.dagSelectedId = null;
      renderGraph();
    });

    // Pan with pointer drag
    let dragging = false;
    let moved = false;
    let startX = 0;
    let startY = 0;
    let origX = 0;
    let origY = 0;

    stage?.addEventListener("pointerdown", (e) => {
      if (e.target.closest("[data-dag-node]")) return;
      dragging = true;
      moved = false;
      startX = e.clientX;
      startY = e.clientY;
      origX = state.dagTransform.x;
      origY = state.dagTransform.y;
      stage.setPointerCapture?.(e.pointerId);
    });
    stage?.addEventListener("pointermove", (e) => {
      if (!dragging) return;
      const dx = e.clientX - startX;
      const dy = e.clientY - startY;
      if (Math.abs(dx) > 3 || Math.abs(dy) > 3) moved = true;
      state.dagTransform.x = origX + dx;
      state.dagTransform.y = origY + dy;
      applyTx();
    });
    stage?.addEventListener("pointerup", () => {
      dragging = false;
    });
    stage?.addEventListener(
      "wheel",
      (e) => {
        if (!e.ctrlKey && !e.metaKey) return;
        e.preventDefault();
        const factor = e.deltaY < 0 ? 1.1 : 0.91;
        state.dagTransform.k = Math.min(2.2, Math.max(0.28, +(state.dagTransform.k * factor).toFixed(3)));
        applyTx();
      },
      { passive: false }
    );

    // Click node -> highlight cone & open drawer
    const nodeById = new Map(visibleNodes.map((n) => [n.id, n]));
    el.querySelectorAll("[data-dag-node]").forEach((g) => {
      const activate = () => {
        if (moved) return;
        const id = g.dataset.dagNode;
        state.dagSelectedId = id;
        renderGraph();
        const node = nodeById.get(id);
        if (!node) return;
        const deps = parents.get(id) || [];
        const dependents = children.get(id) || [];
        openDagNodeDrawer(node, mode, deps, dependents, nodeById);
      };
      g.addEventListener("click", activate);
      g.addEventListener("keydown", (e) => {
        if (e.key === "Enter" || e.key === " ") {
          e.preventDefault();
          activate();
        }
      });
    });

    // Auto-fit once on initial blueprint view if still default
    if (stage && mode === "blueprint" && state.dagTransform.k === 0.95) {
      const totalW = Math.max(1, colsSorted.length) * colGap + 40;
      const fitK = Math.min(0.95, Math.max(0.45, (stage.clientWidth - 28) / totalW));
      state.dagTransform = { x: 14, y: 14, k: +fitK.toFixed(3) };
      applyTx();
    }
  }

  // ==========================================================================
  // VIEW 4: SOURCE-INDEXED CATALOG & THEOREM SEARCH
  // ==========================================================================

  function renderCatalog() {
    const el = document.getElementById("view-catalog");
    const { metrics } = state.atlas;

    el.innerHTML = `
      <div class="section-header">
        <span class="section-eyebrow">100% Source-Indexed Repository Catalog</span>
        <h2 class="section-title">Every module, upstream mapping, and formal symbol linked to GitHub</h2>
        <p class="section-lead">
          Generated automatically from <code class="inline-code">rocq/_CoqProject</code> (${metrics.rocq.modules} modules),
          <code class="inline-code">hol/kernel_v3_complete/hol/</code> (${metrics.hol.modules} modules), and <code class="inline-code">frontend/</code> (${metrics.frontend.modules} files) —
          indexing <strong>${fmtNum(metrics.total_indexed_symbols)}</strong> theorems, lemmas, and definitions with exact line numbers.
        </p>
      </div>

      <div class="subtabs" role="tablist">
        <button type="button" class="chip ${state.catalogTab === "parity" ? "is-active" : ""}" data-cat-tab="parity">Upstream Parity Matrix</button>
        <button type="button" class="chip ${state.catalogTab === "modules" ? "is-active" : ""}" data-cat-tab="modules">All Modules (${metrics.rocq.modules + metrics.hol.modules + metrics.frontend.modules})</button>
        <button type="button" class="chip ${state.catalogTab === "search" ? "is-active" : ""}" data-cat-tab="search">Live Theorem Search (${fmtNum(metrics.total_indexed_symbols)})</button>
      </div>

      <div id="catalog-body"></div>
    `;

    el.querySelectorAll("[data-cat-tab]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.catalogTab = btn.dataset.catTab;
        renderCatalog();
      });
    });

    const body = el.querySelector("#catalog-body");
    if (state.catalogTab === "parity") renderParityTable(body);
    else if (state.catalogTab === "modules") renderModulesBrowser(body);
    else renderTheoremSearch(body);
  }

  function renderParityTable(container) {
    const rows = state.atlas.parity_matrix;
    const showRocq = state.lens !== "hol";
    const showHol = state.lens !== "rocq";

    container.innerHTML = `
      <div class="table-wrap">
        <table class="data-table">
          <thead>
            <tr>
              <th>Subsystem</th>
              <th>Upstream digama0/lean4lean</th>
              ${showRocq ? "<th>Rocq 9.2.0 (rocq/)</th>" : ""}
              ${showHol ? "<th>HOL Light 3.1.0 (v3)</th>" : ""}
              <th>Status &amp; Scope</th>
            </tr>
          </thead>
          <tbody>
            ${rows
              .map(
                (r) => `
              <tr>
                <td>
                  <strong>${esc(r.subsystem)}</strong>
                  <div style="margin-top:4px"><span class="badge">${esc(r.layer)}</span></div>
                </td>
                <td>
                  <div class="file-pill-list">
                    ${r.upstream.map((u) => `<a class="file-pill" href="${esc(u.url)}" target="_blank" rel="noopener noreferrer">${esc(u.label)} ↗</a>`).join("")}
                  </div>
                </td>
                ${showRocq
                  ? `<td><div class="file-pill-list">${r.rocq.map((f) => `<a class="file-pill rocq" href="${esc(f.url)}" target="_blank" rel="noopener noreferrer">${esc(f.label)} ↗</a>`).join("")}</div></td>`
                  : ""}
                ${showHol
                  ? `<td><div class="file-pill-list">${r.hol.map((f) => `<a class="file-pill hol" href="${esc(f.url)}" target="_blank" rel="noopener noreferrer">${esc(f.label)} ↗</a>`).join("")}</div></td>`
                  : ""}
                <td>
                  <span class="badge badge-verified">${esc(r.status)}</span>
                  <div style="margin-top:6px;font-size:0.8rem;color:var(--ink-secondary)">${formatProse(r.notes)}</div>
                </td>
              </tr>
            `
              )
              .join("")}
          </tbody>
        </table>
      </div>
    `;
  }

  function renderModulesBrowser(container) {
    const allMods = [
      ...state.atlas.modules.rocq,
      ...state.atlas.modules.hol,
      ...state.atlas.modules.frontend,
    ];

    const effectiveProver =
      state.moduleFilterProver !== "all"
        ? state.moduleFilterProver
        : state.lens === "both"
        ? "all"
        : state.lens;

    const categories = [...new Set(allMods.map((m) => m.category))].sort();
    const q = state.moduleSearch.trim().toLowerCase();

    let filtered = allMods.filter((m) => {
      if (effectiveProver !== "all" && m.prover !== effectiveProver) return false;
      if (state.moduleFilterCat !== "all" && m.category !== state.moduleFilterCat) return false;
      if (q && !m.name.toLowerCase().includes(q) && !m.file.toLowerCase().includes(q) && !(m.summary || "").toLowerCase().includes(q)) {
        return false;
      }
      return true;
    });

    filtered.sort((a, b) => {
      if (state.moduleSort === "lines") return b.lines - a.lines;
      if (state.moduleSort === "theorems") return b.theorem_count - a.theorem_count;
      return a.name.localeCompare(b.name);
    });

    container.innerHTML = `
      <div class="filter-bar">
        <input type="search" class="text-input" id="mod-search" placeholder="Filter modules by name, path, or description…" value="${esc(state.moduleSearch)}" />
        <select class="select-input" id="mod-prover">
          <option value="all" ${state.moduleFilterProver === "all" ? "selected" : ""}>All Sources (311)</option>
          <option value="rocq" ${state.moduleFilterProver === "rocq" ? "selected" : ""}>Rocq 9.2.0 (${state.atlas.modules.rocq.length})</option>
          <option value="hol" ${state.moduleFilterProver === "hol" ? "selected" : ""}>HOL Light v3 (${state.atlas.modules.hol.length})</option>
          <option value="frontend" ${state.moduleFilterProver === "frontend" ? "selected" : ""}>OCaml Frontend (${state.atlas.modules.frontend.length})</option>
        </select>
        <select class="select-input" id="mod-cat">
          <option value="all">All Categories</option>
          ${categories.map((c) => `<option value="${esc(c)}" ${state.moduleFilterCat === c ? "selected" : ""}>${esc(c)}</option>`).join("")}
        </select>
        <select class="select-input" id="mod-sort">
          <option value="lines" ${state.moduleSort === "lines" ? "selected" : ""}>Sort: Lines of Code</option>
          <option value="theorems" ${state.moduleSort === "theorems" ? "selected" : ""}>Sort: Theorem Count</option>
          <option value="name" ${state.moduleSort === "name" ? "selected" : ""}>Sort: Alphabetical</option>
        </select>
        <span class="badge">${filtered.length} shown</span>
      </div>

      <div class="modules-list" id="modules-list">
        ${filtered
          .map((m) => {
            const isOpen = state.expandedModules.has(m.id);
            const pCls = m.prover === "rocq" ? "badge-rocq" : m.prover === "hol" ? "badge-hol" : "";
            const pLabel = m.prover === "rocq" ? "Rocq" : m.prover === "hol" ? `HOL S${m.session}` : "OCaml";
            return `
              <div class="module-card" data-mod-card="${esc(m.id)}">
                <button type="button" class="module-row" data-toggle-mod="${esc(m.id)}" aria-expanded="${isOpen}">
                  <div class="module-row-left">
                    <span class="badge ${pCls}">${pLabel}</span>
                    <span class="module-name">${esc(m.file)}</span>
                    <span class="badge">${esc(m.category)}</span>
                  </div>
                  <div class="module-row-right">
                    <span>${fmtNum(m.lines)}L</span>
                    ${m.prover !== "frontend" ? `<span>${m.theorem_count} thms · ${m.definition_count} defs</span>` : ""}
                    <span>${isOpen ? "▾" : "▸"}</span>
                  </div>
                </button>
                ${isOpen ? `<div class="module-expand" data-mod-expand="${esc(m.id)}">Loading symbols…</div>` : ""}
              </div>
            `;
          })
          .join("")}
      </div>
    `;

    container.querySelector("#mod-search")?.addEventListener("input", (e) => {
      state.moduleSearch = e.target.value;
      renderModulesBrowser(container);
      const inp = container.querySelector("#mod-search");
      inp?.focus();
      inp?.setSelectionRange(inp.value.length, inp.value.length);
    });
    container.querySelector("#mod-prover")?.addEventListener("change", (e) => {
      state.moduleFilterProver = e.target.value;
      renderModulesBrowser(container);
    });
    container.querySelector("#mod-cat")?.addEventListener("change", (e) => {
      state.moduleFilterCat = e.target.value;
      renderModulesBrowser(container);
    });
    container.querySelector("#mod-sort")?.addEventListener("change", (e) => {
      state.moduleSort = e.target.value;
      renderModulesBrowser(container);
    });

    container.querySelectorAll("[data-toggle-mod]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const id = btn.dataset.toggleMod;
        if (state.expandedModules.has(id)) state.expandedModules.delete(id);
        else state.expandedModules.add(id);
        renderModulesBrowser(container);
      });
    });

    // Hydrate any expanded modules from theorems_index.json
    const openMods = filtered.filter((m) => state.expandedModules.has(m.id));
    if (openMods.length) {
      ensureSymbolIndex().then((idx) => {
        openMods.forEach((m) => {
          const box = container.querySelector(`[data-mod-expand="${CSS.escape(m.id)}"]`);
          if (!box) return;
          const fileIdx = idx.files.indexOf(m.file);
          const syms = fileIdx >= 0 ? idx.symbols.filter((s) => s[2] === fileIdx) : [];
          box.innerHTML = `
            <div style="display:flex;justify-content:space-between;align-items:center;gap:10px;flex-wrap:wrap;margin-bottom:8px;">
              <p style="margin:0;font-size:0.84rem;color:var(--ink-secondary);max-width:72ch;">${esc(m.summary || "Formal verification module in " + m.file)}</p>
              <a class="gh-link ${m.prover === "rocq" ? "gh-link-rocq" : ""}" href="${esc(m.url)}" target="_blank" rel="noopener noreferrer">Open full file on GitHub ↗</a>
            </div>
            ${m.imports?.length
              ? `<div style="margin-bottom:10px;font-size:0.76rem;color:var(--ink-muted);"><strong>Imports (${m.imports.length}):</strong> ${m.imports.slice(0, 18).map((x) => `<code class="inline-code">${esc(x)}</code>`).join(" ")}${m.imports.length > 18 ? ` +${m.imports.length - 18} more` : ""}</div>`
              : ""}
            ${syms.length
              ? `<div class="symbol-list">
                   ${syms
                     .slice(0, 60)
                     .map((s) => {
                       const url = ghSymbolUrl(m.file, s[6], s[7]);
                       return `
                         <div class="symbol-item">
                           <div class="symbol-item-head">
                             <div>
                               <span class="badge ${s[5] ? "badge-verified" : ""}">${esc(s[4])}</span>
                               <span class="symbol-item-name" style="margin-left:6px">${esc(s[3])}</span>
                             </div>
                             <a class="gh-link ${m.prover === "rocq" ? "gh-link-rocq" : ""}" href="${esc(url)}" target="_blank" rel="noopener noreferrer">L${s[6]}–L${s[7]} ↗</a>
                           </div>
                           <pre class="code-pre" style="padding:8px 10px;font-size:0.75rem;"><code>${highlightFormal(s[8], m.prover)}</code></pre>
                         </div>
                       `;
                     })
                     .join("")}
                   ${syms.length > 60 ? `<p style="font-size:0.8rem;color:var(--ink-muted);margin:4px 0 0;">Showing first 60 of ${syms.length} symbols in this module. Use Live Theorem Search to filter all symbols.</p>` : ""}
                 </div>`
              : `<p style="font-size:0.82rem;color:var(--ink-muted);margin:0;">Runtime/transport OCaml module (no formal prover declarations inside this file).</p>`}
          `;
        });
      });
    }
  }

  function renderTheoremSearch(container) {
    container.innerHTML = `
      <div class="filter-bar">
        <input type="search" class="text-input" id="sym-search" placeholder="Search 7,500+ theorems &amp; defs (e.g. church_rosser, VEnvSound, cached_stream, 976, substDF)…" value="${esc(state.symbolQuery)}" />
        <select class="select-input" id="sym-prover">
          <option value="all" ${state.symbolProver === "all" ? "selected" : ""}>Both Provers</option>
          <option value="rocq" ${state.symbolProver === "rocq" ? "selected" : ""}>Rocq (.v)</option>
          <option value="hol" ${state.symbolProver === "hol" ? "selected" : ""}>HOL Light (.ml)</option>
        </select>
        <select class="select-input" id="sym-kind">
          <option value="theorems" ${state.symbolKind === "theorems" ? "selected" : ""}>Theorems &amp; Lemmas Only</option>
          <option value="defs" ${state.symbolKind === "defs" ? "selected" : ""}>Definitions &amp; Inductives</option>
          <option value="all" ${state.symbolKind === "all" ? "selected" : ""}>All Symbols</option>
        </select>
        <span class="badge" id="sym-count-badge">Loading index…</span>
      </div>
      <div class="symbol-list" id="sym-results"></div>
    `;

    const runSearch = () => {
      ensureSymbolIndex().then((idx) => {
        const q = state.symbolQuery.trim().toLowerCase();
        const terms = q ? q.split(/\s+/).filter(Boolean) : [];
        const matches = [];
        for (const s of idx.symbols) {
          if (state.symbolProver !== "all" && s[0] !== state.symbolProver) continue;
          if (state.symbolKind === "theorems" && !s[5]) continue;
          if (state.symbolKind === "defs" && s[5]) continue;
          if (terms.length) {
            const hay = `${s[3]} ${s[1]} ${s[8]}`.toLowerCase();
            if (!terms.every((t) => hay.includes(t))) continue;
          }
          matches.push(s);
          if (matches.length >= 80 && !terms.length) break;
        }

        const badge = container.querySelector("#sym-count-badge");
        if (badge) {
          badge.textContent = terms.length
            ? `${fmtNum(matches.length)} matches`
            : `Showing top ${matches.length} of ${fmtNum(idx.count)} symbols`;
        }

        const list = container.querySelector("#sym-results");
        if (!list) return;
        if (!matches.length) {
          list.innerHTML = `<p style="color:var(--ink-muted);padding:16px 4px;">No formal symbols matched "${esc(state.symbolQuery)}".</p>`;
          return;
        }
        list.innerHTML = matches
          .slice(0, 80)
          .map((s) => {
            const file = idx.files[s[2]];
            const url = ghSymbolUrl(file, s[6], s[7]);
            const isRocq = s[0] === "rocq";
            return `
              <div class="symbol-item">
                <div class="symbol-item-head">
                  <div style="display:flex;align-items:center;gap:6px;flex-wrap:wrap;">
                    <span class="badge ${isRocq ? "badge-rocq" : "badge-hol"}">${isRocq ? "Rocq" : "HOL Light"}</span>
                    <span class="badge ${s[5] ? "badge-verified" : ""}">${esc(s[4])}</span>
                    <span class="symbol-item-name">${esc(s[3])}</span>
                  </div>
                  <a class="gh-link ${isRocq ? "gh-link-rocq" : ""}" href="${esc(url)}" target="_blank" rel="noopener noreferrer">${esc(file)}:L${s[6]} ↗</a>
                </div>
                <pre class="code-pre" style="padding:8px 10px;font-size:0.75rem;"><code>${highlightFormal(s[8], s[0])}</code></pre>
              </div>
            `;
          })
          .join("");
      });
    };

    let timer = null;
    container.querySelector("#sym-search")?.addEventListener("input", (e) => {
      state.symbolQuery = e.target.value;
      clearTimeout(timer);
      timer = setTimeout(runSearch, 120);
    });
    container.querySelector("#sym-prover")?.addEventListener("change", (e) => {
      state.symbolProver = e.target.value;
      runSearch();
    });
    container.querySelector("#sym-kind")?.addEventListener("change", (e) => {
      state.symbolKind = e.target.value;
      runSearch();
    });

    runSearch();
  }

  // ==========================================================================
  // VIEW 5: SKEPTIC'S AUDIT, TRUST BOUNDARIES & LIVE ARENA EVIDENCE
  // ==========================================================================

  function renderAudit() {
    const el = document.getElementById("view-audit");
    const { trust_boundaries, arena, milestones, meta } = state.atlas;

    const q = state.bugFilter.trim().toLowerCase();
    const filteredBugs = arena.documented_bugs.filter(
      (b) => !q || b.id.toLowerCase().includes(q) || b.description.toLowerCase().includes(q)
    );

    el.innerHTML = `
      <div class="section-header">
        <span class="section-eyebrow">Don't Trust Prose — Audit Every Claim</span>
        <h2 class="section-title">Trust boundaries, reproducible zero-axiom audits, and live Lean 4.36.0 Arena results</h2>
        <p class="section-lead">
          Convincing a skeptical formal-methods reviewer requires showing <em>both</em> what is machine-checked with zero axioms
          and exactly where the trusted computing base (TCB) and foundational boundaries sit.
        </p>
      </div>

      <div class="trust-grid">
        <article class="trust-card">
          <span class="badge badge-verified">Machine-Checked · 0 Added Axioms</span>
          <h3>Formally Verified Core</h3>
          <ul>
            ${trust_boundaries.machine_checked.map((x) => `<li>${formatProse(x)}</li>`).join("")}
          </ul>
        </article>
        <article class="trust-card">
          <span class="badge badge-hol">Trusted Logical Foundations</span>
          <h3>Proof Assistant Kernels</h3>
          <ul>
            ${trust_boundaries.foundations_trusted.map((x) => `<li>${formatProse(x)}</li>`).join("")}
          </ul>
        </article>
        <article class="trust-card">
          <span class="badge badge-scope">Outside Proof Boundary (TCB)</span>
          <h3>Unverified Runtime Transport</h3>
          <ul>
            ${trust_boundaries.unverified_tcb.map((x) => `<li>${formatProse(x)}</li>`).join("")}
          </ul>
        </article>
      </div>

      <section aria-labelledby="scope-heading">
        <div class="section-header">
          <span class="section-eyebrow">Radical Engineering Transparency · GAP_ANALYSIS.md §3</span>
          <h2 class="section-title" id="scope-heading">Inherent foundational &amp; runtime TCB boundaries</h2>
        </div>
        <div class="scope-grid">
          ${trust_boundaries.transparent_scope
            .map(
              (s) => `
            <article class="scope-card">
              <h3>${formatProse(s.title)}</h3>
              <p>${formatProse(s.body)}</p>
              <a class="gh-link" href="${esc(s.url)}" target="_blank" rel="noopener noreferrer">Read ${esc(s.link_label)} ↗</a>
            </article>
          `
            )
            .join("")}
        </div>
      </section>

      <section aria-labelledby="repro-heading">
        <div class="section-header">
          <span class="section-eyebrow">Reproducible Verification Commands</span>
          <h2 class="section-title" id="repro-heading">Re-run the full zero-axiom audit locally</h2>
        </div>
        <div class="cmd-list">
          ${trust_boundaries.audit_commands
            .map(
              (c, idx) => `
            <div class="cmd-card">
              <div class="cmd-card-head">
                <span>${esc(c.title)}</span>
                <button type="button" class="btn btn-sm copy-cmd-btn" data-cmd-idx="${idx}">Copy</button>
              </div>
              <div class="cmd-card-body">
                <pre class="code-pre" style="border-radius:4px;border:1px solid var(--border);"><code>${esc(c.cmd)}</code></pre>
                <p class="cmd-expected">✓ Expected: ${esc(c.expected)}</p>
              </div>
            </div>
          `
            )
            .join("")}
        </div>
      </section>

      <hr class="divider" />

      <section aria-labelledby="arena-heading">
        <div class="section-header">
          <span class="section-eyebrow">Empirical Validation · Oracle-Free Execution</span>
          <h2 class="section-title" id="arena-heading">Live Lean 4.36.0 Kernel Arena Benchmarks</h2>
          <p class="section-lead">
            Both checkers receive only the raw <code class="inline-code">.ndjson</code> export with zero oracle access.
            Expected accept/reject labels are checked strictly after exit.
          </p>
        </div>

        <div class="arena-split">
          <div class="arena-panel">
            <span class="badge badge-rocq">Rocq Extracted Binary · build/rocq-check</span>
            <h3>${arena.rocq_live.passed} / ${arena.rocq_live.total_cases} Live Exports PASS</h3>
            <p style="font-size:0.84rem;color:var(--ink-secondary);margin:0 0 14px;">
              <strong>${arena.rocq_live.wrong_verdicts} wrong verdicts</strong> · <strong>${arena.rocq_live.declines} safe fuel decline</strong> · ${arena.rocq_live.timeouts} extreme <code class="inline-code">perf/*</code> timeouts at ${arena.rocq_live.timeout_limit_sec}s.
            </p>
            ${arena.rocq_live.categories
              .map((cat) => {
                const pct = Math.round((cat.passed / cat.total) * 100);
                return `
                  <div class="bar-row">
                    <div class="bar-row-head">
                      <span><code class="inline-code">${esc(cat.name)}</code> — ${esc(cat.note)}</span>
                      <strong style="font-family:var(--font-mono)">${cat.passed}/${cat.total}</strong>
                    </div>
                    <div class="bar-track">
                      <div class="bar-fill ${pct < 100 ? "partial" : ""}" style="width:${pct}%"></div>
                    </div>
                  </div>
                `;
              })
              .join("")}
          </div>

          <div class="arena-panel">
            <span class="badge badge-hol">HOL Light v3 Fork Server · Theorem-Producing</span>
            <h3>${arena.hol_v3_live.passed} / ${arena.hol_v3_live.total_smoke} Live Smoke PASS + 104 / 104 Entries</h3>
            <p style="font-size:0.84rem;color:var(--ink-secondary);margin:0 0 12px;">
              Every live verdict is backed by a closed LCF theorem <code class="inline-code">|- l4_file_verdict649 ... = 0 | 1</code> with <code class="inline-code">axioms=3</code>.
            </p>
            <div class="table-wrap">
              <table class="data-table" style="font-size:0.78rem;">
                <thead>
                  <tr><th>Arena Export</th><th>Verdict</th><th>HOL Certificate</th></tr>
                </thead>
                <tbody>
                  ${arena.hol_v3_live.smoke_cases
                    .map(
                      (c) => `
                    <tr>
                      <td><code class="inline-code">${esc(c.id)}</code></td>
                      <td><span class="badge ${c.outcome === "PASS" ? "badge-verified" : "badge-scope"}">${esc(c.outcome)}</span></td>
                      <td style="font-family:var(--font-mono);font-size:0.72rem;color:var(--ink-secondary)">${esc(c.thm)}</td>
                    </tr>
                  `
                    )
                    .join("")}
                </tbody>
              </table>
            </div>
          </div>
        </div>

        <div style="margin-top:26px;">
          <div style="display:flex;justify-content:space-between;align-items:center;gap:12px;flex-wrap:wrap;margin-bottom:10px;">
            <div>
              <h3 style="font-family:var(--font-serif);font-size:1.35rem;margin:0 0 4px;">Real Lean Kernel Soundness Exploits Caught (Documented from <a href="${esc(arena.manifest_url)}" target="_blank" rel="noopener noreferrer">arena/manifest.json ↗</a>)</h3>
              <p style="margin:0;font-size:0.86rem;color:var(--ink-secondary);">All 40/40 live <code class="inline-code">bad/bugs/*</code> exports are rejected with 0 wrong verdicts. Below are the ${arena.documented_bugs.length} pinned manifest exploits with full descriptions.</p>
            </div>
            <input type="search" class="text-input" id="bug-filter-input" placeholder="Filter soundness bugs (e.g. imax, proj, rec, ctor)…" value="${esc(state.bugFilter)}" style="max-width:320px;" />
          </div>
          <div class="bugs-grid">
            ${filteredBugs
              .map(
                (b) => `
              <article class="bug-card">
                <div class="bug-card-head">
                  <code class="inline-code" style="font-weight:600">${esc(b.id)}</code>
                  <span class="badge badge-verified">${esc(b.rocq_verdict)}</span>
                </div>
                <p>${formatProse(b.summary || b.description)}</p>
                <div style="margin-top:8px;font-family:var(--font-mono);font-size:0.72rem;color:var(--ink-muted);">
                  Expected: ${esc(b.expected)} · Lean ${esc(b.lean_version || "4.x")} · ${esc(b.hol_v3_note)}
                </div>
              </article>
            `
              )
              .join("")}
          </div>
        </div>
      </section>

      <hr class="divider" />

      <section aria-labelledby="history-heading">
        <div class="section-header">
          <span class="section-eyebrow">Derivation Provenance · Git History</span>
          <h2 class="section-title" id="history-heading">${milestones.length}-Milestone End-to-End Derivation Timeline</h2>
          <p class="section-lead">
            Every milestone was independently verified with zero axioms and committed to <a href="${esc(meta.docs.port_report)}" target="_blank" rel="noopener noreferrer">END_TO_END_PORT_REPORT.md ↗</a>.
          </p>
        </div>
        <div class="timeline">
          ${milestones
            .map(
              (m) => `
            <article class="timeline-item">
              <div class="timeline-num">M${esc(m.num)}</div>
              <div>
                <div class="timeline-head">
                  <h4>${esc(m.title)}</h4>
                  <a class="gh-link" href="${esc(m.commit_url)}" target="_blank" rel="noopener noreferrer">${esc(m.sha)} ↗</a>
                </div>
                <p>${formatProse(m.summary)}</p>
              </div>
            </article>
          `
            )
            .join("")}
        </div>
      </section>
    `;

    el.querySelectorAll(".copy-cmd-btn").forEach((btn) => {
      btn.addEventListener("click", () => {
        const idx = Number(btn.dataset.cmdIdx);
        copyText(trust_boundaries.audit_commands[idx].cmd, btn);
      });
    });

    el.querySelector("#bug-filter-input")?.addEventListener("input", (e) => {
      state.bugFilter = e.target.value;
      renderAudit();
      const inp = el.querySelector("#bug-filter-input");
      inp?.focus();
      inp?.setSelectionRange(inp.value.length, inp.value.length);
    });
  }

  // ==========================================================================
  // SLIDE-OVER INSPECTOR DRAWER
  // ==========================================================================

  function showDrawer(eyebrow, title, bodyHtml) {
    const backdrop = document.getElementById("drawer-backdrop");
    const drawer = document.getElementById("inspector-drawer");
    document.getElementById("drawer-eyebrow").textContent = eyebrow;
    document.getElementById("drawer-title").innerHTML = formatProse(title);
    document.getElementById("drawer-body").innerHTML = bodyHtml;
    backdrop.hidden = false;
    drawer.hidden = false;
    drawer.setAttribute("aria-hidden", "false");
    document.getElementById("drawer-close-btn")?.focus();
  }

  function closeDrawer() {
    const backdrop = document.getElementById("drawer-backdrop");
    const drawer = document.getElementById("inspector-drawer");
    backdrop.hidden = true;
    drawer.hidden = true;
    drawer.setAttribute("aria-hidden", "true");
  }

  function openTreeNodeDrawer(node, tree) {
    const showRocq = state.lens !== "hol";
    const showHol = state.lens !== "rocq";

    const html = `
      <div class="drawer-section">
        <div style="display:flex;flex-wrap:wrap;gap:6px;margin-bottom:10px;">
          <span class="badge badge-verified">${esc(node.role)}</span>
          <span class="badge">${esc(tree.short_title)}</span>
          ${node.upstream ? `<a class="file-pill" href="${esc(node.upstream)}" target="_blank" rel="noopener noreferrer">Upstream digama0/lean4lean ↗</a>` : ""}
        </div>
        <p style="margin:0 0 10px;font-size:0.93rem;">${formatProse(node.plain)}</p>
        <p style="margin:0;font-size:0.86rem;color:var(--ink-secondary);"><strong>Why this step is essential:</strong> ${formatProse(node.why)}</p>
      </div>
      ${showRocq && node.rocq ? `<div class="drawer-section"><h4>Rocq 9.2.0 Formal Statement</h4>${renderCodeAnchorCard(node.rocq, "rocq")}</div>` : ""}
      ${showHol && node.hol ? `<div class="drawer-section"><h4>HOL Light 3.1.0 Formal Statement</h4>${renderCodeAnchorCard(node.hol, "hol")}</div>` : ""}
    `;
    showDrawer(`Derivation Step · ${tree.short_title}`, node.title, html);
  }

  function openDagNodeDrawer(node, mode, deps, dependents, nodeById) {
    const showRocq = state.lens !== "hol";
    const showHol = state.lens !== "rocq";

    let formalHtml = "";
    if (mode === "blueprint") {
      formalHtml = `
        ${showRocq && node.rocq ? `<div class="drawer-section"><h4>Rocq 9.2.0 Anchor</h4>${renderCodeAnchorCard(node.rocq, "rocq")}</div>` : ""}
        ${showHol && node.hol ? `<div class="drawer-section"><h4>HOL Light 3.1.0 Anchor</h4>${renderCodeAnchorCard(node.hol, "hol")}</div>` : ""}
      `;
    } else {
      const pCls = mode === "rocq" ? "gh-link-rocq" : "";
      formalHtml = `
        <div class="drawer-section">
          <h4>Source Module</h4>
          <p style="margin:0 0 10px;font-size:0.86rem;color:var(--ink-secondary);">
            <code class="inline-code">${esc(node.file)}</code> · ${fmtNum(node.lines)} lines · ${node.theorems} theorems
          </p>
          <a class="gh-link ${pCls}" href="${esc(node.url)}" target="_blank" rel="noopener noreferrer">Open source file on GitHub ↗</a>
        </div>
      `;
    }

    const html = `
      <div class="drawer-section">
        <div style="display:flex;flex-wrap:wrap;gap:6px;margin-bottom:10px;">
          <span class="badge">${esc(node.category)}</span>
          ${node.upstream ? `<a class="file-pill" href="${esc(node.upstream)}" target="_blank" rel="noopener noreferrer">Upstream Lean4Lean ↗</a>` : ""}
          ${node.tree ? `<button type="button" class="btn btn-sm" id="drawer-go-tree" data-tree="${esc(node.tree)}">Open Derivation Tree →</button>` : ""}
        </div>
        <p style="margin:0;font-size:0.92rem;color:var(--ink-secondary);">${formatProse(node.summary || "Core verified module.")}</p>
      </div>

      ${formalHtml}

      <div class="drawer-section">
        <h4>Direct Dependencies / Premises (${deps.length})</h4>
        ${deps.length
          ? `<div class="dep-pills">${deps.map((id) => `<button type="button" class="dep-pill-btn" data-jump-dag="${esc(id)}">← ${esc(nodeById.get(id)?.label || id)}</button>`).join("")}</div>`
          : `<p style="margin:0;font-size:0.82rem;color:var(--ink-muted);">Foundational root node (no internal dependencies in this view).</p>`}
      </div>

      <div class="drawer-section">
        <h4>Used By / Dependents (${dependents.length})</h4>
        ${dependents.length
          ? `<div class="dep-pills">${dependents.map((id) => `<button type="button" class="dep-pill-btn" data-jump-dag="${esc(id)}">${esc(nodeById.get(id)?.label || id)} →</button>`).join("")}</div>`
          : `<p style="margin:0;font-size:0.82rem;color:var(--ink-muted);">Top-level endpoint node.</p>`}
      </div>
    `;

    showDrawer(mode === "blueprint" ? "Blueprint Node" : `${mode.toUpperCase()} Module`, node.title || node.label, html);

    const drawerBody = document.getElementById("drawer-body");
    drawerBody.querySelector("#drawer-go-tree")?.addEventListener("click", (e) => {
      closeDrawer();
      navigate("trees", e.currentTarget.dataset.tree);
    });
    drawerBody.querySelectorAll("[data-jump-dag]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const nextId = btn.dataset.jumpDag;
        state.dagSelectedId = nextId;
        renderGraph();
        const nextNode = nodeById.get(nextId);
        if (nextNode) {
          // Re-trigger click on the graph node to recompute edges cleanly
          document.querySelector(`[data-dag-node="${CSS.escape(nextId)}"]`)?.dispatchEvent(new Event("click"));
        }
      });
    });
  }

  // ==========================================================================
  // GLOBAL SEARCH / COMMAND PALETTE MODAL
  // ==========================================================================

  function openSearchModal() {
    const backdrop = document.getElementById("search-modal-backdrop");
    const input = document.getElementById("global-search-input");
    backdrop.hidden = false;
    input.focus();
    input.select();
    renderSearchModalResults();
  }

  function closeSearchModal() {
    document.getElementById("search-modal-backdrop").hidden = true;
  }

  function renderSearchModalResults() {
    const input = document.getElementById("global-search-input");
    const resEl = document.getElementById("search-modal-results");
    const q = (input?.value || "").trim().toLowerCase();
    const scope = state.searchModalScope;

    const hits = [];

    // 1. Search derivation trees & nodes
    if (scope === "all" || scope === "trees") {
      state.atlas.derivation_trees.forEach((t) => {
        const walk = (n) => {
          const hay = `${t.title} ${n.title} ${n.plain} ${n.rocq?.name || ""} ${n.hol?.name || ""}`.toLowerCase();
          if (!q || hay.includes(q)) {
            hits.push({
              type: "tree",
              badge: "Derivation Tree",
              badgeCls: "badge-verified",
              title: n.title,
              sub: `${t.short_title} · ${n.rocq?.name || ""} / ${n.hol?.name || ""}`,
              action: () => {
                closeSearchModal();
                state.collapsedNodes.clear();
                navigate("trees", t.id);
              },
            });
          }
          (n.children || []).forEach(walk);
        };
        walk(t.root);
      });
    }

    // 2. Search Arena bugs
    if (scope === "all" || scope === "bugs") {
      state.atlas.arena.documented_bugs.forEach((b) => {
        const hay = `${b.id} ${b.description}`.toLowerCase();
        if (!q || hay.includes(q)) {
          hits.push({
            type: "bug",
            badge: "Arena Bug",
            badgeCls: "badge-scope",
            title: b.id,
            sub: b.summary,
            action: () => {
              closeSearchModal();
              state.bugFilter = b.id;
              navigate("audit");
            },
          });
        }
      });
    }

    // 3. Search indexed Rocq & HOL symbols
    const renderHitList = (allHits) => {
      if (!allHits.length) {
        resEl.innerHTML = `<p style="padding:18px;text-align:center;color:var(--ink-muted);margin:0;">No matches found for "${esc(q)}".</p>`;
        return;
      }
      const sliced = allHits.slice(0, 45);
      resEl.innerHTML = sliced
        .map(
          (h, idx) => `
        <button type="button" class="search-hit" data-hit-idx="${idx}">
          <div class="search-hit-top">
            <span class="search-hit-name">${formatProse(h.title)}</span>
            <span class="badge ${h.badgeCls}">${esc(h.badge)}</span>
          </div>
          <div class="search-hit-sub">${esc(h.sub)}</div>
        </button>
      `
        )
        .join("");
      resEl.querySelectorAll("[data-hit-idx]").forEach((btn) => {
        btn.addEventListener("click", () => sliced[Number(btn.dataset.hitIdx)].action());
      });
    };

    if (scope === "all" || scope === "rocq" || scope === "hol") {
      ensureSymbolIndex().then((idx) => {
        const terms = q ? q.split(/\s+/).filter(Boolean) : [];
        let symAdded = 0;
        for (const s of idx.symbols) {
          if (scope === "rocq" && s[0] !== "rocq") continue;
          if (scope === "hol" && s[0] !== "hol") continue;
          if (!q && !s[5]) continue;
          if (terms.length) {
            const hay = `${s[3]} ${s[1]}`.toLowerCase();
            if (!terms.every((t) => hay.includes(t))) continue;
          }
          const file = idx.files[s[2]];
          const url = ghSymbolUrl(file, s[6], s[7]);
          hits.push({
            type: "symbol",
            badge: s[0] === "rocq" ? `Rocq · ${s[4]}` : `HOL · ${s[4]}`,
            badgeCls: s[0] === "rocq" ? "badge-rocq" : "badge-hol",
            title: s[3],
            sub: `${file}:L${s[6]} — Open on GitHub ↗`,
            action: () => {
              window.open(url, "_blank", "noopener,noreferrer");
            },
          });
          symAdded++;
          if (symAdded >= 30) break;
        }
        renderHitList(hits);
      });
    } else {
      renderHitList(hits);
    }
  }

  // ==========================================================================
  // FOOTER & BOOTSTRAP
  // ==========================================================================

  function renderFooter() {
    const { meta, metrics } = state.atlas;
    document.getElementById("header-repo-link").href = meta.repo_url;
    document.getElementById("footer-provenance").innerHTML =
      `Built directly from <a href="${esc(meta.repo_url)}/commit/${esc(meta.git_ref)}" target="_blank" rel="noopener noreferrer"><code>${esc(meta.git_ref_short)}</code></a> · ` +
      `${metrics.rocq.modules} Rocq modules (${fmtNum(metrics.rocq.lines)}L) + ${metrics.hol.modules} HOL Light v3 modules (${fmtNum(metrics.hol.lines)}L) · ` +
      `Indexed ${esc(meta.generated_at)}`;

    const links = [
      ["README", meta.docs.readme],
      ["FINAL_REPORT", meta.docs.final_report],
      ["GAP_ANALYSIS", meta.docs.gap_analysis],
      ["TRUST_AUDIT", meta.docs.trust_audit],
      ["HOL v3 Status", meta.docs.hol_status],
      ["Upstream lean4lean", meta.upstream_url],
    ];
    document.getElementById("footer-links").innerHTML = links
      .map(([label, href]) => `<a href="${esc(href)}" target="_blank" rel="noopener noreferrer">${esc(label)} ↗</a>`)
      .join("");
  }

  function wireGlobalControls() {
    document.querySelectorAll(".nav-tab").forEach((btn) => {
      btn.addEventListener("click", () => navigate(btn.dataset.view));
    });
    document.querySelectorAll(".lens-btn").forEach((btn) => {
      btn.addEventListener("click", () => setLens(btn.dataset.lens));
    });
    document.getElementById("theme-toggle-btn")?.addEventListener("click", toggleTheme);
    document.getElementById("drawer-close-btn")?.addEventListener("click", closeDrawer);
    document.getElementById("drawer-backdrop")?.addEventListener("click", closeDrawer);

    document.getElementById("open-search-btn")?.addEventListener("click", openSearchModal);
    document.getElementById("close-search-btn")?.addEventListener("click", closeSearchModal);
    document.getElementById("search-modal-backdrop")?.addEventListener("click", (e) => {
      if (e.target.id === "search-modal-backdrop") closeSearchModal();
    });

    let searchTimer = null;
    document.getElementById("global-search-input")?.addEventListener("input", () => {
      clearTimeout(searchTimer);
      searchTimer = setTimeout(renderSearchModalResults, 100);
    });

    document.querySelectorAll("#search-modal-filters .chip").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.searchModalScope = btn.dataset.scope;
        document.querySelectorAll("#search-modal-filters .chip").forEach((b) => {
          b.classList.toggle("is-active", b.dataset.scope === state.searchModalScope);
        });
        renderSearchModalResults();
      });
    });

    window.addEventListener("keydown", (e) => {
      const inInput = ["INPUT", "TEXTAREA", "SELECT"].includes(document.activeElement?.tagName);
      if ((e.key === "k" && (e.metaKey || e.ctrlKey)) || (e.key === "/" && !inInput)) {
        e.preventDefault();
        openSearchModal();
      } else if (e.key === "Escape") {
        closeSearchModal();
        closeDrawer();
      }
    });

    window.addEventListener("hashchange", applyRouteFromHash);
  }

  async function init() {
    initTheme();
    wireGlobalControls();
    try {
      const res = await fetch("./data/proof_atlas.json");
      if (!res.ok) throw new Error(`Failed to fetch proof_atlas.json (${res.status})`);
      state.atlas = await res.json();
      document.getElementById("loading-state").hidden = true;
      renderFooter();
      applyRouteFromHash();
    } catch (err) {
      document.getElementById("loading-state").innerHTML = `
        <p style="color:var(--rocq);font-weight:600;">Could not load Proof Atlas data.</p>
        <p style="font-size:0.86rem;color:var(--ink-muted);">${esc(err.message)}</p>
      `;
    }
  }

  document.addEventListener("DOMContentLoaded", init);
})();
