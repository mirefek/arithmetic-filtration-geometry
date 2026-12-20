const fs = require("node:fs");
const path = require("node:path");
const data = JSON.parse(fs.readFileSync(0, "utf8"));
const layout = fs.readFileSync(path.join(__dirname, "layout.js"), "utf8");
const out = process.argv[2];
const modes = [
  ["structures", false, "structure-dependencies"],
  ["inheritance", false, "structure-inheritance"],
  ["all", false, "definition-dependencies-reduced"],
  ["all", true, "definition-dependencies"],
];
const render = new Function("data", layout + "\nreturn {graph, palette};")(data);
function dot(view) {
  const q = JSON.stringify;
  const ids = new Map(view.nodes.map((n, i) => [n.id, "n" + i]));
  const lines = [
    "digraph DefinitionDependencies {",
    '  graph [rankdir=TB, bgcolor="#fafbfd", pad=0.25, nodesep=0.32, ranksep=0.85, splines=spline, outputorder=edgesfirst, fontname="Helvetica", labelloc=t, label=' + q(data.status) + "];",
    '  node [shape=box, style="rounded,filled", fontname="Helvetica", fontsize=11, penwidth=1.5, margin="0.13,0.10", fillcolor="#ffffff"];',
    '  edge [color="#71859c", arrowsize=0.65, penwidth=0.9];',
  ];
  for (const n of view.nodes) {
    lines.push("  " + ids.get(n.id) + " [label=" + q(n.label + "\n" + n.kind + " · " + n.module) +
      ", tooltip=" + q(n.id) + ", color=" + q(render.palette[n.module] || "#697889") + "];");
  }
  for (const e of view.edges) {
    lines.push("  " + ids.get(e.source) + " -> " + ids.get(e.target) +
      (e.kind === "extends" ? ' [color="#b94a36", style=dashed, arrowhead=empty, arrowsize=1, penwidth=2.1, weight=6]' : "") + ";");
  }
  return lines.concat("}", "").join("\n");
}
for (const [mode, show, name] of modes) {
  const view = render.graph(mode, show, true);
  fs.writeFileSync(path.join(out, name + ".svg"), view.svg);
  fs.writeFileSync(path.join(out, name + ".dot"), dot(view));
  console.log(name, view.nodes.length, "nodes", view.edges.length, "edges");
}
