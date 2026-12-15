// Exercise the same KaTeX code and options that will run offline.
const fs = require("node:fs");
const katex = require("katex");
const { chapters } = JSON.parse(fs.readFileSync(0, "utf8"));
const errors = new Map();
let total = 0;
for (const ch of Object.values(chapters)) {
  ch.math.forEach(([tex, displayMode], i) => {
    total++;
    try {
      const markup = katex.renderToString(tex, {
        macros: { ...ch.macros }, displayMode, throwOnError: true, trust: false,
        strict: "error", output: "htmlAndMathml"
      });
      if (markup.includes("katex-error")) throw new Error("Error markup");
    } catch (e) {
      const message = e.message.replace(/^KaTeX parse error: /, "").split(" at position")[0];
      const key = message.slice(0, 100);
      if (!errors.has(key)) errors.set(key, { count: 0, example: ch.ch + "/" + i + " " + tex.slice(0, 90) });
      errors.get(key).count++;
    }
  });
}
console.log(total, "expressions checked with KaTeX", katex.version);
for (const [message, { count, example }] of errors) console.error(count, message, example);
if (errors.size) process.exitCode = 1;
