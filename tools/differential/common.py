"""Node.js setup shared by differential runners."""

NODE_22 = r"""
if (process.versions.node.split(".")[0] !== "22") throw Error("use Node.js v22");
"""

LOAD_WASM = r"""
function loadWasm(code, importError = "unexpected imports") {
  const mod = new WebAssembly.Module(Buffer.from(code, "base64"));
  if (WebAssembly.Module.imports(mod).length) throw Error(importError);
  return new WebAssembly.Instance(mod).exports;
}
"""

LOAD_MODULES = LOAD_WASM + r"""
const cfg = JSON.parse(require("node:fs").readFileSync(0, "utf8"));
const unpack = s => Buffer.from(s, "base64");
const modules = {};
for (const [name, wasm] of Object.entries(cfg.modules)) {
  modules[name] = loadWasm(wasm, name + " has imports");
}
"""
