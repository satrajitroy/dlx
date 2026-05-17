// server/rocq-adapter.js

// Temporary adapter while we wire the real generated Rocq/Melange module.
// Later this file will import the actual generated JS module.

import * as DLX from "../_build/default/generated/DancingLinks.js";

export function listDLXExports() {
  return Object.keys(DLX).sort();
}

export function echoInput(input) {
  return {
    ok: true,
    received: input
  };
}

export function inspectRocqModules() {
  const interesting = [
    "DLX",
    "DLXGeneric",
    "GeneralSudokuDLX",
    "ColoredDLXGeneric",
    "GeneralSudokuColoredDLX",
    "AssignmentDLX",
    "GeneratedAssignmentDLX",
    "GeneratedWarehouse"
  ];

  const result = {};

  for (const name of interesting) {
    const value = DLX[name];

    result[name] = {
      type: typeof value,
      keys:
        value && typeof value === "object"
          ? Object.keys(value).sort()
          : []
    };
  }

  return result;
}