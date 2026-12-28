import { test } from "node:test";
import assert from "node:assert/strict";
import { logicProgress, logicRoute, previousProof } from "./logic-worlds.mjs";

const id = "g/wyqtor/anatomy-of-theoretical-physics-lab";
const oldId = id.slice(0, -4);
const sizes = { Logic: 5, Cases: 4, Contraposition: 4, Gates: 6, Quantifiers: 5, Witnesses: 6 };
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
  assert.equal(updated.data.Cases[1].code, "new");
  assert.equal(updated.data.Logic[6].code, "old");
  assert.equal(updated.data.Witnesses[6].code, "intro");
  assert.equal(updated.data.Quantifiers, undefined);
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
