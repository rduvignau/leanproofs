#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
lake build

lake env lean --stdin <<'LEAN'
import UnknownSimulation
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let mut theorems := #[]
  for (name, info) in env.constants do
    if (`UnknownSimulation).isPrefixOf name then
      if let .thmInfo _ := info then
        if (Meta.declFromEqLikeName env name).isNone then
          theorems := theorems.push name
  for name in theorems.qsort (fun a b => decide (a.toString < b.toString)) do
    let axioms ← collectAxioms name
    logInfo m!"{name}: {axioms.toList}"
LEAN
