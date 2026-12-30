// The first two lectures were rebuilt in small steps on 2026-12-29, with new
// worlds. Every earlier theorem is still there. This file knows where each one
// went, so that saved games and bookmarks from older layouts keep working.
const gameId = "g/wyqtor/anatomy-of-theoretical-physics-lab";

// World -> [number of levels, the world you come from]. Used for the "just
// proved" highlight in the inventory when you enter a world.
export const worlds = {
  Implication: [9], AndOr: [9, "Implication"], Negation: [6, "AndOr"], Classical: [10, "Negation"],
  Nand: [6, "Classical"], Predicates: [11, "Classical"], Order: [11, "Predicates"],
  Proofs: [8, "Predicates"], Consistency: [7, "Proofs"], QuizLogic: [6, "Order"],
  Sets: [5, "Order"], Pairs: [9, "Sets"], Comprehension: [9, "Pairs"], Carving: [6, "Comprehension"],
  PowerSets: [9, "Carving"], Infinity: [6, "PowerSets"], Foundation: [10, "Infinity"],
  Products: [8, "Foundation"], QuizSets: [6, "Products"],
};

const at = text => text.trim().split(/\s+/).map(place => {
  const [, world, level] = place.match(/^([A-Za-z]+)(\d+)$/);
  return [world, Number(level)];
});

// The first Logic Lab had one Logic world with 30 levels. Two later layouts cut
// the same list into six and then three worlds.
const logic = at(`
  Implication1 Implication2 AndOr1 AndOr2 Implication6 AndOr6 AndOr7 Negation2 Negation6
  AndOr3 Negation4 Classical4 Classical6 Nand3 Nand4 Classical7 Nand5 Nand6 Nand1
  Predicates2 Predicates4 Predicates6 Predicates10 Predicates11
  Order1 Order2 Order4 Order8 Order10 Order11`);

// Retired world -> the new place of its level 1, 2, 3, …
// If two saves claim the same place, the world further up in this list wins:
// it belongs to the more recent layout.
export const moved = {
  Contraposition: logic.slice(9, 19),
  Quantifiers: logic.slice(19, 30),
  Cases: logic.slice(5, 9),
  Gates: logic.slice(13, 19),
  Witnesses: logic.slice(24, 30),
  Logic: logic,
  ProofTheory: at("Proofs3 Consistency4 Consistency5 Proofs8 Consistency2 Consistency6 Consistency7"),
  Axioms: at(`Sets5 Sets3 Comprehension2 Pairs3 Pairs9 Comprehension6 Comprehension9
    Carving6 Carving2 Carving5`),
  Constructions: at(`Infinity6 Infinity1 Infinity2 PowerSets9 PowerSets4 Foundation3 Foundation5
    Foundation6 Foundation10 Products3 Products6 Products8`),
};

// A bookmark to a level opens the same theorem. A bookmark to a retired world, or
// to a number it never had, opens the introduction of the world that comes first now.
export function logicRoute(parts) {
  if (parts.slice(0, 3).join("/") !== gameId || parts[3] !== "world") return parts;
  const [world, kind, value] = parts.slice(4);
  const places = Object.hasOwn(moved, world ?? "") ? moved[world] : undefined;
  if (!places) return parts;
  const [target, level] = (kind === "level" && places[Number(value) - 1]) || [places[0][0], 0];
  return [...parts.slice(0, 4), target, "level", String(level), ...parts.slice(7)];
}

// Applied whenever a saved game is read or imported. Whole records move, with
// drafts and opened hints. Nothing is thrown away: if two saves have a record for
// the same theorem, a solved one beats an unsolved one, and the other is kept in
// `previousDrafts`. A new world counts as not yet read, because its text is new.
export function logicProgress(id, progress) {
  if (id !== gameId || !progress?.data) return progress;
  const old = Object.keys(moved).filter(world => progress.data[world]);
  if (!old.length) return progress;
  const data = { ...progress.data };
  const spare = { ...progress.previousDrafts };
  const from = {};
  for (const world of old) {
    const rest = { ...data[world] };
    delete data[world];
    for (const [n, [target, level]] of moved[world].entries()) {
      const record = rest[n + 1];
      delete rest[n + 1];
      if (record == null) continue;
      const place = target + "/" + level, name = world + "/" + (n + 1);
      const current = data[target]?.[level];
      if (current != null && (current.completed || !record.completed)) {
        spare[name] = record;
        continue;
      }
      if (current != null) spare[from[place] ?? place] = current;
      from[place] = name;
      data[target] = { readIntro: false, ...data[target], [level]: record };
    }
    delete rest.readIntro;
    delete rest[0];
    for (const [key, value] of Object.entries(rest)) spare[world + "/" + key] = value;
  }
  const migrated = { ...progress, data };
  if (Object.keys(spare).length) migrated.previousDrafts = spare;
  return migrated;
}

export function previousProof(world, level, tile) {
  const [, before] = worlds[world] ?? [];
  if (level === 1 && before) return tile.world === before && tile.level === worlds[before][0];
  return tile.world === world && tile.level === level - 1;
}
