// Public IDs and the last original Logic level in each world. Keep this table
// stable for players returning to a saved game or an old bookmark.
const gameId = "g/wyqtor/anatomy-of-theoretical-physics-lab";
export const chapters = [
  ["Logic", 5], ["Cases", 9], ["Contraposition", 13],
  ["Gates", 19], ["Quantifiers", 24], ["Witnesses", 30],
];

export function locate(original) {
  if (!Number.isInteger(original) || original < 1) return;
  let previous = 0;
  for (const [world, end] of chapters) {
    if (original <= end) return [world, original - previous];
    previous = end;
  }
}

// Map an old link before the level resolver can reject its out-of-range ID.
export function logicRoute(parts) {
  if (parts.slice(0, 3).join("/") !== gameId || parts[3] !== "world" ||
      parts[4] !== "Logic" || parts[5] !== "level") return parts;
  const destination = locate(Number(parts[6]));
  if (!destination || destination[0] === "Logic") return parts;
  const result = parts.slice();
  result[4] = destination[0];
  result[6] = String(destination[1]);
  return result;
}

// A read-time view works for both local saves and imported progress JSON.
// The normal next save persists it. Keep the original object untouched, and
// move each entire level record (draft, completion, hints and cursor state).
export function logicProgress(id, progress) {
  const legacy = progress?.data?.Logic;
  if (id !== gameId || !legacy) return progress;
  let data;
  for (const key of Object.keys(legacy)) {
    const target = locate(Number(key));
    if (!target || target[0] === "Logic") continue;
    const [world, level] = target;
    if (progress.data[world]?.[level] != null) continue;
    data ??= { ...progress.data, Logic: { ...legacy } };
    data[world] = { readIntro: true, ...data[world], [level]: legacy[key] };
    delete data.Logic[key];
  }
  return data ? { ...progress, data } : progress;
}

// Preserve the inventory's "just proved" highlight on entry to a new chapter.
export function previousProof(world, level, tile) {
  const index = chapters.findIndex(([id]) => id === world);
  if (level === 1 && index > 0) {
    const [prior, last] = locate(chapters[index - 1][1]);
    return tile.world === prior && tile.level === last;
  }
  return tile.world === world && tile.level === level - 1;
}
