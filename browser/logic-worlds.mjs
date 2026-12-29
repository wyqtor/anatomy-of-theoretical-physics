// Coordinates in the original 30-level Logic Lab. The first world keeps its
// ID for the browser probe and old links. Other first halves keep their IDs too.
const gameId = "g/wyqtor/anatomy-of-theoretical-physics-lab";
export const chapters = [["Logic", 9], ["Contraposition", 19], ["Quantifiers", 30]];
// Retired ID, first original level, count. The other three IDs never moved.
const retired = [["Cases", 6, 4], ["Gates", 14, 6], ["Witnesses", 25, 6]];

export function locate(original) {
  if (!Number.isInteger(original) || original < 1) return;
  let previous = 0;
  for (const [world, end] of chapters) {
    if (original <= end) return [world, original - previous];
    previous = end;
  }
}

// Former chapter intros point at the first puzzle in that section.
export function logicRoute(parts) {
  if (parts.slice(0, 3).join("/") !== gameId || parts[3] !== "world") return parts;
  const [world, kind, value] = parts.slice(4);
  if (kind !== undefined && kind !== "level") return parts;
  const n = kind === undefined ? 0 : Number(value);
  let target;
  if (world === "Logic") {
    target = locate(n);
    if (!target || target[0] === world) return parts;
  } else {
    const source = retired.find(([name]) => name === world);
    if (!source || !Number.isInteger(n) || n < 0 || n > source[2]) return parts;
    target = locate(source[1] + Math.max(1, n) - 1);
  }
  return [...parts.slice(0, 4), target[0], "level", String(target[1]), ...parts.slice(7)];
}

// Read-time migration for local storage and JSON imports. Move entire records,
// including drafts, cursor positions and hint history. A six-world save can
// contain stale pre-split records. In a collision prefer the newer chapter
// and retain the other draft outside data, so it cannot count as a second win.
export function logicProgress(id, progress) {
  if (id !== gameId || !progress?.data) return progress;
  const source = progress.data;
  const overflow = Object.keys(source.Logic ?? {}).filter(k => Number(k) > 9 && locate(Number(k)));
  if (!overflow.length && !retired.some(([old]) => source[old])) return progress;
  const data = { ...source };
  const migrated = { ...progress, data };
  const edit = world => {
    if (data[world] === source[world]) data[world] = { readIntro: true, ...source[world] };
    return data[world];
  };
  function move(old, key, original, preferSource = false) {
    const [world, n] = locate(original);
    const record = source[old][key];
    if (record == null) return;
    const dest = edit(world);
    if (dest[n] != null) {
      const conflict = preferSource ? world + "/" + n : old + "/" + key;
      migrated.previousDrafts = { ...migrated.previousDrafts,
        [conflict]: preferSource ? dest[n] : record };
    }
    if (preferSource || dest[n] == null) dest[n] = record;
    delete edit(old)[key];
  }
  for (const [old, start, count] of retired) {
    if (!source[old]) continue;
    const [world] = locate(start);
    if (source[old].readIntro) edit(world).readIntro = true;
    for (let n = 1; n <= count; n++) move(old, n, start + n - 1, old === "Cases");
    // Discard only the redundant chapter metadata, never unknown level data.
    if (Object.keys(data[old]).every(key => key === "readIntro" || key === "0")) delete data[old];
  }
  for (const key of overflow) move("Logic", key, Number(key));
  return migrated;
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
