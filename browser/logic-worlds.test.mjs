import { test } from "node:test";
import assert from "node:assert/strict";
import { logicProgress, logicRoute, previousProof } from "./logic-worlds.mjs";

const id = "g/wyqtor/anatomy-of-theoretical-physics-lab";
const oldId = id.slice(0, -4);
const sizes = { Logic: 9, Contraposition: 10, Quantifiers: 11 };
const link = (world, n, game = id) => [ ...game.split("/"), "world", world, "level", String(n) ];

test("all 30 bookmarks and entire level records follow the same path", () => {
  const Logic = { readIntro: true };
  for (let n = 30; n > 0; --n) {
    Logic[n] = { completed: n < 18, code: "draft " + n, help: [n], selections: [{ line: n }] };
  }
  const save = { inventory: ["intro"], difficulty: 2, data: { Logic, Maps: { readIntro: false } } };
  const before = structuredClone(save);
  const updated = logicProgress(id, save);
  assert.deepEqual(save, before);
  assert.deepEqual(updated.inventory, save.inventory);
  assert.equal(updated.difficulty, save.difficulty);
  assert.equal(updated.data.Maps, save.data.Maps);
  let n = 0;
  for (const [world, size] of Object.entries(sizes)) {
    assert.equal(Object.keys(updated.data[world]).length, size + 1);
    for (let i = 1; i <= size; ++i) {
      const current = link(world, i);
      assert.deepEqual(logicRoute(link("Logic", ++n)), current);
      assert.equal(logicRoute(current), current);
      assert.deepEqual(updated.data[world][i], before.data.Logic[n]);
    }
  }
  assert.equal(n, 30);
  assert.equal(logicProgress(id, updated), updated);
});

test("sparse and mixed saves keep current work and never populate unvisited worlds", () => {
  const save = { data: { Logic: { 6: { code: "old" }, 30: { code: "intro" } },
                         Cases: { 1: { code: "new" } } } };
  const updated = logicProgress(id, save);
  assert.equal(updated.data.Logic[6].code, "new");
  assert.equal(updated.previousDrafts["Logic/6"].code, "old");
  assert.equal(updated.data.Quantifiers[11].code, "intro");
  assert.equal(updated.data.Contraposition, undefined);
  assert.equal(logicProgress(id, updated), updated);
});

test("ignore the separate 16-level game, introductions and unrelated links", () => {
  const save = { data: { Logic: { 9: { completed: true } } } };
  assert.equal(logicProgress(oldId, save), save);
  for (const route of [link("Logic", 9, oldId), link("Logic", 0), link("Logic", 31),
                       link("Maps", 6), [], id.split("/")]) {
    assert.equal(logicRoute(route), route);
  }
});

test("each new first level highlights the last proof from its predecessor", () => {
  let previous;
  for (const [world, size] of Object.entries(sizes)) {
    if (previous) assert.ok(previousProof(world, 1, previous));
    assert.ok(previousProof(world, 2, { world, level: 1 }));
    assert.ok(!previousProof(world, 1, { world, level: 1 }));
    previous = { world, level: size };
  }
  assert.ok(!previousProof("ProofTheory", 1, previous));
  assert.ok(previousProof("ProofTheory", 2, { world: "ProofTheory", level: 1 }));
});

test("every bookmark and draft in a six-world save reaches the corresponding puzzle", () => {
  const chapters = [
    ["Logic", 5, "Logic", 0], ["Cases", 4, "Logic", 5],
    ["Contraposition", 4, "Contraposition", 0], ["Gates", 6, "Contraposition", 4],
    ["Quantifiers", 5, "Quantifiers", 0], ["Witnesses", 6, "Quantifiers", 5],
  ];
  const sample = { data: { Maps: { readIntro: true } }, inventory: ["rw"], difficulty: 2 };
  for (const [world, size] of chapters) {
    const saved = sample.data[world] = { readIntro: true };
    for (let n = 1; n <= size; ++n)
      saved[n] = { code: world + n, completed: n % 2 === 0, selections:[n], help:[n + 1] };
  }
  const before = structuredClone(sample);
  const updated = logicProgress(id, sample);
  assert.deepEqual(before, sample);
  assert.deepEqual(Object.keys(updated.data).sort(), ["Contraposition","Logic","Maps","Quantifiers"]);
  assert.equal(updated.data.Maps, sample.data.Maps);
  for (const [world, count, target, offset] of chapters) {
    for (let i = 1; i <= count; ++i) {
      assert.deepEqual(logicRoute(link(world, i)), link(target, offset + i));
      assert.deepEqual(updated.data[target][offset + i], before.data[world][i]);
    }
    if (offset > 0) {
      assert.deepEqual(logicRoute(link(world, 0)), link(target, offset + 1));
      assert.deepEqual(logicRoute(link(world, 0).slice(0, 5)), link(target, offset + 1));
      for (const invalid of [link(world, count + 1), link(world, 2, oldId), link(world, -1)])
        assert.equal(logicRoute(invalid), invalid);
    }
  }
  assert.equal(logicProgress(id, updated), updated);
});

test("a lone retired world migrates without Logic and a mixed save keeps the freshest work", () => {
  const only = { data: { Gates: { 4: { code: "unfold Nand" } } } };
  const migrated = logicProgress(id, only);
  assert.deepEqual(migrated.data, { Contraposition: { readIntro:true, 8:{ code:"unfold Nand" } } });
  const mixed = { data: { Logic: { 14: { code: "first" } }, Gates: { 1: {code:"second"} },
                         Contraposition: { 5: { code:"current" } } } };
  const result = logicProgress(id, mixed);
  assert.equal(result.data.Contraposition[5].code, "current");
  assert.equal(result.previousDrafts["Logic/14"].code, "first");
  assert.equal(result.previousDrafts["Gates/1"].code, "second");
  assert.equal(result.data.Gates, undefined);
  assert.equal(logicProgress(id, result), result);
});
