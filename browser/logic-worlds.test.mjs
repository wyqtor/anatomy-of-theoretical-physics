import { test } from "node:test";
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { logicProgress, logicRoute, moved, previousProof, worlds } from "./logic-worlds.mjs";

const id = "g/wyqtor/anatomy-of-theoretical-physics-lab";
const link = (world, n, game = id) => [...game.split("/"), "world", world, "level", String(n)];
const levels = new URL("../Game/Levels/", import.meta.url);
const files = world => readdirSync(new URL(world + "/", levels)).filter(f => /^L\d+_.*\.lean$/.test(f)).sort();

// The theorem names in the order of the worlds that are gone.
const names = {
  Logic: `tautology_id logic_keep_first logic_take_second modus_ponens logic_compose logic_offer_right or_swap
    ex_falso logic_eliminate logic_and_swap logic_contra_forward logic_double_neg contrapositive nand_not
    nand_and logic_switch nand_or nand_imp count_operators logic_every logic_echo logic_carry exists_def
    forall_iff_not_exists exists_forall_swap logic_fixed_addend swap_fails exists_unique_iff collecting
    logic_detector_array`,
  ProofTheory: `M_preserves_tautology every_line_tautology proves_iff_tautology contradictory_axioms
    drop_tautology propositional_logic_consistent loose_reading_explodes`,
  Axioms: `empty_unique eq_iff_subset russell pair_symm three_elements keep_or_send comprehension no_universe
    complement intersection`,
  Constructions: `naturals_exist single_injective single_ne_empty subset_pair all_four no_self_member
    no_two_cycle pair_cancel ordered_pair product_exists notes_container_too_small choice_for_free`,
};
for (const world in names) names[world] = names[world].trim().split(/\s+/);
Object.assign(names, { Cases: names.Logic.slice(5, 9), Contraposition: names.Logic.slice(9, 19),
  Gates: names.Logic.slice(13, 19), Quantifiers: names.Logic.slice(19), Witnesses: names.Logic.slice(24) });

test("the table of worlds agrees with the level files", () => {
  for (const [world, [size, before]] of Object.entries(worlds)) {
    assert.equal(files(world).length, size, world);
    assert.ok(before === undefined || worlds[before], world);
  }
  for (const world in moved) assert.throws(() => files(world), world);
});

test("every old level leads to the level that proves the same theorem", () => {
  assert.deepEqual(Object.keys(names).sort(), Object.keys(moved).sort());
  for (const [world, list] of Object.entries(names)) {
    assert.equal(moved[world].length, list.length, world);
    for (const [i, name] of list.entries()) {
      const [target, n] = moved[world][i];
      const text = readFileSync(new URL(target + "/" + files(target)[n - 1], levels), "utf8");
      assert.match(text, new RegExp("^Statement " + name + "\\b", "m"), world + " " + (i + 1));
      assert.deepEqual(logicRoute(link(world, i + 1)), link(target, n));
    }
  }
});

test("other bookmarks: retired worlds open an introduction, everything else stays", () => {
  assert.deepEqual(logicRoute(link("Logic", 0)), link("Implication", 0));
  assert.deepEqual(logicRoute([...id.split("/"), "world", "Axioms"]), link("Sets", 0));
  assert.deepEqual(logicRoute(link("Gates", 99)), link("Nand", 0));
  for (const route of [link("Implication", 3), link("Maps", 6), link("Logic", 9, id.slice(0, -4)), [],
                       id.split("/"), [...id.split("/"), "world"], link("toString", 1)])
    assert.equal(logicRoute(route), route);
});

for (const [layout, old] of [["one world", ["Logic"]], ["three worlds", ["Logic", "Contraposition", "Quantifiers"]],
    ["six worlds", ["Logic", "Cases", "Contraposition", "Gates", "Quantifiers", "Witnesses"]]]) {
  test("a full save from the layout with " + layout + " keeps every record", () => {
    const sizes = { "one world": { Logic: 30 }, "three worlds": { Logic: 9 },
      "six worlds": { Logic: 5, Contraposition: 4, Quantifiers: 5 } }[layout];
    const save = { inventory: ["intro"], difficulty: 2, data: { Maps: { readIntro: true, 1: { completed: true } } } };
    for (const world of [...old, "ProofTheory", "Axioms", "Constructions"]) {
      save.data[world] = { readIntro: true };
      for (let n = 1; n <= (sizes[world] ?? moved[world].length); ++n)
        save.data[world][n] = { completed: n % 3 > 0, code: names[world][n - 1], help: [n], selections: [n] };
    }
    const before = structuredClone(save);
    const now = logicProgress(id, save);
    assert.deepEqual(save, before);
    assert.equal(now.data.Maps, save.data.Maps);
    assert.deepEqual([now.inventory, now.difficulty, now.previousDrafts], [["intro"], 2, undefined]);
    const seen = new Map();
    for (const [world, records] of Object.entries(now.data)) {
      if (world === "Maps") continue;
      assert.ok(worlds[world], world);
      assert.equal(records.readIntro, false);
      for (const [n, record] of Object.entries(records)) if (n !== "readIntro") seen.set(record.code, [world, Number(n)]);
    }
    assert.equal(seen.size, 59);
    for (const world of old) for (const [n, record] of Object.entries(before.data[world]))
      if (n !== "readIntro") {
        const [target, level] = moved[world][n - 1];
        assert.deepEqual(now.data[target][level], record);
      }
    assert.equal(logicProgress(id, now), now);
  });
}

test("two records for one theorem: solved wins, then the newer layout, and both are kept", () => {
  const now = logicProgress(id, { data: {
    Logic: { 14: { code: "oldest" }, 15: { code: "solved", completed: true }, 99: { code: "?" } },
    Gates: { 1: { code: "older" }, 2: { code: "draft" } },
    Contraposition: { 5: { code: "newer" } },
    Nand: { readIntro: true, 1: { code: "here already", completed: true } },
  } });
  assert.deepEqual(now.data, { Nand: { readIntro: true, 1: { code: "here already", completed: true },
    3: { code: "newer" }, 4: { code: "solved", completed: true } } });
  assert.deepEqual(now.previousDrafts, { "Gates/1": { code: "older" }, "Logic/14": { code: "oldest" },
    "Gates/2": { code: "draft" }, "Logic/99": { code: "?" } });
  assert.equal(logicProgress(id, now), now);
});

test("saves of other games and fresh saves are left alone", () => {
  const save = { data: { Logic: { 9: { completed: true } } } };
  assert.equal(logicProgress(id.slice(0, -4), save), save);
  const fresh = { data: {}, inventory: [] };
  assert.equal(logicProgress(id, fresh), fresh);
  assert.equal(logicProgress(id, undefined), undefined);
});

test("entering a world highlights the last theorem of the one before", () => {
  assert.ok(previousProof("Classical", 1, { world: "Negation", level: 6 }));
  assert.ok(previousProof("Sets", 1, { world: "Order", level: 11 }));
  assert.ok(!previousProof("Sets", 1, { world: "Sets", level: 1 }));
  assert.ok(previousProof("Sets", 2, { world: "Sets", level: 1 }));
  assert.ok(previousProof("Maps", 2, { world: "Maps", level: 1 }));
  assert.ok(!previousProof("Maps", 1, { world: "Order", level: 11 }));
});
