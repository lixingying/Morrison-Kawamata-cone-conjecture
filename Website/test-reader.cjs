// Optional end-to-end checks. Use a local Chrome with Playwright and no network.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const {pathToFileURL} = require("node:url");
const {chromium} = require("playwright");

const file = path.resolve(process.argv[2] || "Papers/build/main/Proof.html");
const base = pathToFileURL(file).href;

async function exercise(page) {
  const errors = [];
  page.on("pageerror", e => errors.push(e.message.slice(0, 300)));
  page.on("console", m => { if (m.type() === "error") errors.push(m.text().slice(0, 200)); });
  page.on("request", r => { if (/^https?:/.test(r.url())) errors.push(r.url()); });
  page.setDefaultTimeout(8000);
  await page.goto(base);
  const {pdf, sha256, pagesAt, total, edges, proof, sections, parts} = await page.evaluate(() => {
    const d = JSON.parse(document.getElementById("data").textContent);
    return {pdf:d.pdf, sha256:d.sha256, pagesAt:d.pagesAt, total:Object.keys(d.nodes).length,
            edges:Object.values(d.nodes).reduce((s,n) => s+n.inputs.length,0),
            proof:d.nodes.A.proofs[0], sections:d.order.map(n => d.chapters[n].dest),
            parts:d.order.filter(n => d.chapters[n].part?.first === n).map(n => d.chapters[n].part)};
  });
  assert.equal(sha256, createHash("sha256").update(fs.readFileSync(path.join(path.dirname(file), pdf))).digest("hex"));
  assert.equal(await page.locator("[data-node]").count(), total);
  assert.equal(await page.locator("#top-pdf").getAttribute("href"), pdf);
  const click = sel => page.locator(sel).first().click();
  const target = dest => pdf+"#page="+pagesAt[dest];
  const display = sel => page.locator(sel + " .katex-mathml annotation").textContent();
  const repo = "https://github.com/lixingying/Morrison-Kawamata-cone-conjecture";
  const reviewTitle = "AI disclosure and author note";
  const liu = "https://jihaoliu.org/abs/2612.0044/";
  const mail = ["mailto:xingyinglimath@gmail.com", "mailto:lixingying@westlake.edu.cn"];
  assert.equal(await page.locator('meta[name="author"]').getAttribute("content"),"Xingying Li");
  assert.equal(await page.locator(".map-heading .edition-line span").first().innerText(),"Xingying Li");
  assert.equal(await page.locator(".map-heading .edition-line span").count(),2);
  assert.equal(await page.evaluate(() => "date" in JSON.parse(document.getElementById("data").textContent)),false);
  // The link in the review note must restore dependencies even after browsing citations.
  await click('[data-network="citations"]');
  await click('[data-nav="read"]');
  await page.locator("#route .author-details").waitFor();
  assert.equal(await page.locator("#route .author-details strong").innerText(),"Xingying Li");
  assert.match(await page.locator("#route address").innerText(),/Department of Artificial Intelligence, Westlake University/);
  const mailLinks = () => page.locator("#article address a").evaluateAll(a=>a.map(el=>el.getAttribute("href")));
  assert.deepEqual(await mailLinks(), mail);
  assert.equal(await page.locator("#route .repository").getAttribute("href"),repo);
  assert.deepEqual(await page.locator("#contents nav > h3 a").allTextContents(),
      ["Introduction", ...parts.map(p=>"Part "+p.number+" "+p.title), reviewTitle, "References"]);
  assert.equal(await page.locator(".toc-child").count(),25);
  assert.equal(await page.locator('#contents [aria-current="page"]').innerText(),"Introduction");
  await click('#contents [href="#read/section.1"]');
  await page.locator('header[id="section.1"]').waitFor();
  assert.equal(await page.locator(".chapter-header .part-heading").count(),0);
  assert.match(await page.locator(".chapter-header h1").innerText(),/^1\. The smooth case/);
  await click('#contents [href="#read/route"]');
  await click("#route .resources a");
  await page.locator(".chapter-header h1", {hasText:reviewTitle}).waitFor();
  const review = await page.locator("#article p").first().innerText();
  assert.match(review,/OpenAI Codex \(GPT-6\.3 Astra\) to develop the proofs/);
  assert.doesNotMatch(review,/\bCodex\b(?! \(GPT-6\.3 Astra\))/);
  assert.match(review,/Independent AI reviewers \(GPT-6\.3 Astra and Claude Opus 5\.5\) examined the proofs in several rounds/);
  assert.match(review,/three separate rounds, Codex \(GPT-6\.3 Astra\)/);
  assert.match(review,/directed acyclic graph \(DAG\)/);
  assert.match(review,/GitHub repository [^.]+and an interactive map \(Proof\.html\)/);
  assert.doesNotMatch(review,/77 arguments|Scripts also checked/);
  assert.equal(await page.getByRole("link",{name:"GitHub repository"}).getAttribute("href"),repo);
  const disclosure = await page.locator("header.chapter-header").getAttribute("id");
  assert.equal(await page.locator("#page-top a").getAttribute("href"),target(disclosure));
  const note = page.locator("#article > p").nth(1);
  const words = (await note.innerText()).replace(/\s+/g," ");
  assert.match(words,/Jihao Liu \[98, Theorem 1\.3\] and the author independently developed arguments/);
  assert.ok(words.includes("The Git commit (not public at the time) containing the original manuscript is dated 14 December 2026 at 03:39:09."));
  for (const text of ["Beijing time (UTC+8)","15 December 2026 at 10:14:51","18 December 2026 at 01:30:27","01:53:48 on the same day"]) assert.ok(words.includes(text));
  assert.deepEqual(await note.locator("a").evaluateAll(a=>a.map(el=>el.getAttribute("href"))),
    ["#read/cite.Liu26",repo+"/commit/74ab1beb77ff49fdf44b76170e758382d2d9a36d",liu,"https://hexagonmath.org/2612.03531v1"]);
  await note.locator(".citation a").click();
  await page.locator('li[id="cite.Liu26"].landing').waitFor();
  assert.equal(await page.locator('li[id="cite.Liu26"] a').getAttribute("href"),liu);
  assert.equal(await page.locator("#page-top a").getAttribute("href"),target("cite.Liu26"));
  await page.goBack();
  await page.getByRole("link",{name:"interactive map",exact:true}).click();
  await page.locator('.statement .display').waitFor();
  assert.equal(new URL(page.url()).hash,"#map/A");
  assert.equal(await page.locator('[data-network="inputs"]').getAttribute("aria-pressed"),"true");
  await page.goBack();
  await page.locator(".chapter-header h1", {hasText:reviewTitle}).waitFor();
  await click("#article .prev-next a:last-child");
  await page.locator("#article .references").waitFor();
  assert.deepEqual(await mailLinks(),mail);
  await page.keyboard.press("/");
  await page.locator("#query").fill("Xingying Li");
  await click('#search-output [href="#read/route"]');
  await page.locator("#route .author-details").waitFor();
  await click('[data-nav="map"]');
  await page.locator(".cone-actions").waitFor();
  console.log("Author, contact, review section, search and repository links passed.");
  const actions = await display(".cone-actions");
  assert.ok(actions.includes(String.raw`\overline{\operatorname{Mov}}(X)\cap\operatorname{Eff}(X)`));
  assert.equal(await page.locator(".cone-actions .overline-line").count(), 1);
  await click("[data-node=A]");
  await page.locator("[data-tab=needs]").waitFor();
  assert.equal(await display(".statement .display"), actions);
  assert.deepEqual(await page.locator("#relations .ref-number").allTextContents(), ["25.7","26.1"]);
  await click("[data-network=citations]");
  await click("[data-tab=out]");
  await click('#relations [href$="!theorem.25.7"]');
  await page.locator("#article .evidence").waitFor();
  await page.goBack();
  await click("[data-network=inputs]");
  await click(".proof-line a");
  await page.locator(".proof.landing").waitFor();
  assert.equal(await page.locator("#page-top a").getAttribute("href"),target(proof));
  await click('.proof.landing a[href="#read/theorem.A"]');
  await page.locator(".result.landing").waitFor();
  assert.equal(await display(".result.landing .display"), actions);
  await click("[data-action=theme]");
  await page.locator("body.paper-dark").waitFor();
  await click("[data-action=theme]");
  await page.keyboard.press("/");
  await page.locator("#query").fill("25.7");
  await click('#search-output [href="#map/25.7"]');
  await click("[data-action=isolate]");
  assert.equal(await page.locator("[data-action=isolate]").getAttribute("aria-pressed"),"true");
  await click("[data-nav=index]");
  await page.locator("#index-filter").waitFor();
  assert.equal(await page.locator(".index-item").count(),total);
  await page.locator("#kind-filter").selectOption({label:"Theorem"});
  await page.locator("#index-filter").fill("Theorem A");
  assert.equal(await page.locator(".index-item").count(),1);
  await click(".item-title");
  await page.locator(".result.landing").waitFor();
  console.log("Map, links, search, index and themes passed for",total,"results and",edges,"dependency links.");
  assert.deepEqual(parts.map(p=>p.first),["2","4","9","14","18","20","25","26"]);
  assert.deepEqual(await page.locator(".toc-part").evaluateAll(a=>a.map(x=>x.getAttribute("href"))),
                   parts.map(p=>"#read/"+p.dest));
  await click('#article [href="#read/part.4"]');
  await page.locator('header[id="section.14"]').waitFor();
  assert.match(await page.locator(".part-heading").innerText(),/Limits of real dimension five and four/);
  assert.match(await page.locator(".chapter-header .section-title").innerText(),/^14\. /);
  const sizes = await page.evaluate(() => [".part-heading",".section-title","#article > h2"].map(
    key=>parseFloat(getComputedStyle(document.querySelector(key)).fontSize)));
  assert.ok(sizes[0]>sizes[1] && sizes[1]>sizes[2]);
  assert.equal(await page.locator("#page-top a").getAttribute("href"),target("part.4"));
  await page.keyboard.press("/");
  await page.locator("#query").fill("Part VIII");
  await click('#search-output [href="#read/part.8"]');
  await page.locator('header[id="section.26"]').waitFor();
  assert.equal(await page.locator("#page-top a").getAttribute("href"),target("part.8"));
  console.log("Part headings, links from the introduction and search passed.");

  // Follow real fragment changes, waiting for both the jump and the scroll handler.
  for (const width of [1440,390]) {
    await page.setViewportSize({width,height:width>400?946:844});
    const dests = width>400 ? Object.keys(pagesAt) : [...sections, ...parts.map(p=>p.dest), "theorem.A", proof, "theorem.25.7", "theorem.26.1"];
    const failures = await page.evaluate(async ({dests,pagesAt,pdf}) => {
      const tick = () => new Promise(done => requestAnimationFrame(done));
      const problems = [];
      for (const dest of dests) {
        const hash = "#read/"+dest;
        if (location.hash !== hash) {
          await new Promise(resolve => {
            window.addEventListener("hashchange", resolve, {once:true});
            location.hash=hash;
          });
        }
        await document.fonts.ready;
        await tick(); await tick();
        const link = document.querySelector("#page-top a")?.getAttribute("href");
        const el = document.getElementById(dest);
        if (!el || !document.getElementById("article")?.contains(el)) problems.push([dest,"missing"]);
        if (link !== pdf+"#page="+pagesAt[dest]) problems.push([dest,link,pagesAt[dest]]);
        if (document.documentElement.scrollWidth > innerWidth+1) problems.push([dest,"overflow",document.documentElement.scrollWidth]);
        if (document.querySelector(".katex-error, #article [data-m]:empty")) problems.push([dest,"math"]);
        if (problems.length>8) break;
      }
      return problems;
    }, {dests,pagesAt,pdf});
    assert.deepEqual(failures,[]);
    console.log(width+"px ·",dests.length,"destinations and PDF jumps passed.");
  }
  await click(".toc-open");
  await click('#contents [href="#read/part.4"]');
  await page.locator('header[id="section.14"]').waitFor();
  assert.equal(await page.locator("#page-top a").getAttribute("href"),target("part.4"));
  await click(".toc-open");
  const top = (await page.locator(".toc-cap").boundingBox());
  for (const key of ["part.4","section.14"]) {
    const link = await page.locator('#contents [href="#read/'+key+'"]').boundingBox();
    assert.ok(link.y>=top.y+top.height-1 && link.y+link.height<=844, "Current heading hidden on mobile");
  }
  await click('#contents [href="#read/route"]');
  await page.locator("header#route").waitFor();
  await click("[data-nav=map]");
  await page.locator(".star-map").waitFor();
  assert.equal(await display(".cone-actions"), actions);
  await page.setViewportSize({width:320,height:740});
  const fits = sel => page.locator(sel).evaluate(async el => {
    await document.fonts.ready;
    return el.scrollWidth <= el.clientWidth + 1;
  });
  assert.ok(await fits(".cone-actions"));
  await click('[data-nav="read"]');
  await page.locator("#route .author-details").waitFor();
  assert.ok(await fits("#route .author-details"));
  await click('[data-nav="map"]');
  await page.locator(".cone-actions").waitFor();
  await click("[data-node=A]");
  await page.locator(".statement .display .katex").waitFor();
  assert.ok(await fits(".statement .display"));
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth+1),true);
  assert.deepEqual(errors,[]);
  console.log("Mobile navigation passed. No page errors or external requests.");
}

(async () => {
  const browser = await chromium.launch({channel:"chrome", headless:true, chromiumSandbox:true,
                                         args:["--disable-background-networking","--no-first-run"]});
  try {
    await exercise(await browser.newPage({offline:true,locale:"en-US",reducedMotion:"reduce",
                                           viewport:{width:1440,height:946}}));
  } finally {
    await browser.close();
  }
})().catch(e => { console.error(e.message.slice(0,750), e.stack?.split("\n").filter(s=>s.includes(" at ")).slice(-4)); process.exitCode=1; });
