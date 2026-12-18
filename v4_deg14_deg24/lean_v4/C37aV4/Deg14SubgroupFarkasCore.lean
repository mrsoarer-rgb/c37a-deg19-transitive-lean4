/-
  C37aV4.Deg14SubgroupFarkasCore — Standalone Zero-Mathlib Exact Integer Z-Farkas Verifier
  for (n = 14, d = 5) Automorphism Subgroups & Conjugacy Classes across all 29 Krawtchouk profiles!
  Imports C37aV4.Deg14Krawtchouk (which kernel-verifies all 29 exact Krawtchouk profiles).
-/

import C37aV4.Deg14Krawtchouk

namespace C37aV4.Deg14SubgroupFarkasCore

open C37aV4.Deg14Krawtchouk

def popcnt14 (m : Nat) : Nat := Id.run do
  let mut x := m
  let mut c := 0
  while x > 0 do
    c := c + (x % 2)
    x := x / 2
  return c

def pow2Nat : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2Nat k

def canSS (szs : Array Nat) (tgt : Nat) : Bool := Id.run do
  let mut dp := Array.replicate (tgt + 1) false
  dp := dp.set! 0 true
  for s in szs do
    if s ≤ tgt then
      let mut j := tgt
      while j ≥ s do
        if dp[j - s]! then dp := dp.set! j true
        if j == 0 then break
        j := j - 1
  return dp[tgt]!

structure SubgrpData where
  nVars : Nat
  nC : Nat
  reps : Array Nat
  sizes : Array Int
  wts : Array Nat
  Bc : Array Int
  lowMap : Array Int   -- size 16384: maps mask of wt<=5 to col j (or -1)

def buildSubgrpData (gens : List (Array Nat)) : SubgrpData := Id.run do
  let mut tabs : Array (Array Nat × Array Nat) := #[]
  for perm in gens do
    let mut lo := Array.replicate 128 0
    let mut hi := Array.replicate 128 0
    for m in [:128] do
      let mut v1 := 0; let mut v2 := 0
      for b in [:7] do
        if (m / pow2Nat b) % 2 == 1 then
          v1 := v1 + pow2Nat perm[b]!
          v2 := v2 + pow2Nat perm[b + 7]!
      lo := lo.set! m v1
      hi := hi.set! m v2
    tabs := tabs.push (lo, hi)
  let mut oidArr := Array.replicate 16384 (-1 : Int)
  let mut orbs : Array (Array Nat) := #[]
  for s in [:16384] do
    if oidArr[s]! == -1 then
      let oid := Int.ofNat orbs.size
      oidArr := oidArr.set! s oid
      let mut q : Array Nat := #[s]
      let mut idx := 0
      while idx < q.size do
        let u := q[idx]!; idx := idx + 1
        let ulo := u % 128; let uhi := u / 128
        for (lo, hi) in tabs do
          let v := lo[ulo]! + hi[uhi]!
          if oidArr[v]! == -1 then
            oidArr := oidArr.set! v oid
            q := q.push v
      orbs := orbs.push q
  let nVars := orbs.size
  let reps := orbs.map (fun o => o[0]!)
  let sizes := orbs.map (fun o => Int.ofNat o.size)
  let wts := reps.map popcnt14
  let mut lowOrbs : Array Nat := #[]
  let mut lowMap := Array.replicate 16384 (-1 : Int)
  for o in [:nVars] do
    if wts[o]! ≤ 5 then
      let j := Int.ofNat lowOrbs.size
      lowOrbs := lowOrbs.push o
      for m in orbs[o]! do
        lowMap := lowMap.set! m j
  let nC := lowOrbs.size
  let Bc := lowOrbs.map (fun oid =>
    let w := wts[oid]!
    Int.ofNat (pow2Nat (if w > 0 then w - 1 else 0)))
  return { nVars, nC, reps, sizes, wts, Bc, lowMap }

def computeRowA (sd : SubgrpData) (o : Nat) : Array (Nat × Int) := Id.run do
  let mask := sd.reps[o]!
  let mut bits : Array Nat := #[]
  for b in [:14] do
    if (mask / pow2Nat b) % 2 == 1 then bits := bits.push b
  let nb := bits.size
  let mut counts := Array.replicate sd.nC (0 : Int)
  let addMask (c : Array Int) (m : Nat) : Array Int :=
    let j := sd.lowMap[m]!
    if j ≥ 0 then
      let jn := j.toNat
      c.set! jn (c[jn]! + 1)
    else c
  counts := addMask counts 0
  for i1 in [:nb] do
    let m1 := pow2Nat bits[i1]!
    counts := addMask counts m1
    for i2 in [i1 + 1:nb] do
      let m2 := m1 + pow2Nat bits[i2]!
      counts := addMask counts m2
      for i3 in [i2 + 1:nb] do
        let m3 := m2 + pow2Nat bits[i3]!
        counts := addMask counts m3
        for i4 in [i3 + 1:nb] do
          let m4 := m3 + pow2Nat bits[i4]!
          counts := addMask counts m4
          for i5 in [i4 + 1:nb] do
            let m5 := m4 + pow2Nat bits[i5]!
            counts := addMask counts m5
  let mut out : Array (Nat × Int) := #[]
  for j in [:sd.nC] do
    if counts[j]! != 0 then out := out.push (j, counts[j]!)
  return out

def parsePairs (s : String) : List (Nat × Int) :=
  if s.isEmpty then []
  else
    (s.splitOn ",").map (fun item =>
      match item.splitOn ":" with
      | [a, b] => (a.toNat!, b.toInt!)
      | _ => (0, 0))

def parseInts (s : String) : Array Int :=
  if s.isEmpty then #[]
  else ((s.splitOn ",").map (fun a => a.toInt!)).toArray

/-- Verify ALL compatible Krawtchouk profiles of a (14, 5) subgroup!
    `profCerts` is an array of `(pidx, treeStr)`. Checks:
      (1) All 29 Krawtchouk profiles in Deg14Krawtchouk are valid
      (2) Every subset-sum-compatible profile out of the 29 has a certified tree in `profCerts`
      (3) Every leaf in every tree satisfies strict integer contradiction `c_term + x_term + const_term < 0`. -/
def verifyDeg14Subgroup (gens : List (Array Nat)) (expectedLeaves : Nat)
    (profCerts : Array (Nat × String)) : Bool := Id.run do
  let sd := buildSubgrpData gens
  let mut byW : Array (Array Nat) := Array.replicate 15 #[]
  for o in [:sd.nVars] do
    let w := sd.wts[o]!
    byW := byW.set! w (byW[w]!.push sd.sizes[o]!.toNat)
  let mut rowCache : Array (Option (Array (Nat × Int))) := Array.replicate sd.nVars none
  let mut totLeaves : Nat := 0
  let profilesArr := (validProfiles29.map List.toArray).toArray
  for pidx in [:29] do
    let nw := profilesArr[pidx]!
    let mut compat := true
    for w in [2:14] do
      if !canSS byW[w]! nw[w]! then
        compat := false; break
    if compat then
      let found := profCerts.find? (fun (i, _) => i == pidx)
      let treeStr ← match found with
        | some (_, s) => pure s
        | none => return false
      let toks := (treeStr.splitOn ";").toArray
      let mut pos : Nat := 0
      let mut lb := Array.replicate sd.nVars (0 : Int)
      let mut ub := Array.replicate sd.nVars (1 : Int)
      for o in [:sd.nVars] do
        let w := sd.wts[o]!
        if w == 0 || (w == 12 && nw[12]! == 0) || (w == 13 && nw[13]! == 0) then
          lb := lb.set! o 0; ub := ub.set! o 0
        else if w == 1 || w == 14 || (w == 2 && nw[2]! == 91) then
          lb := lb.set! o 1; ub := ub.set! o 1
      let mut stack : Array (Nat × Nat × Int × Int) := #[(0, 0, 0, 0)]
      while !stack.isEmpty do
        let (st, v, ol, ou) := stack.back!
        stack := stack.pop
        if st == 2 then
          lb := lb.set! v ol; ub := ub.set! v ou
        else if st == 1 then
          lb := lb.set! v 1; ub := ub.set! v 1
          stack := stack.push (2, v, ol, ou)
          stack := stack.push (0, 0, 0, 0)
        else
          if pos >= toks.size then return false
          let tok := toks[pos]!; pos := pos + 1
          if tok.startsWith "B" then
            let bv := ((tok.drop 1).toString).toNat!
            let cl := lb[bv]!; let cu := ub[bv]!
            lb := lb.set! bv 0; ub := ub.set! bv 0
            stack := stack.push (1, bv, cl, cu)
            stack := stack.push (0, 0, 0, 0)
          else if tok.startsWith "L" then
            let body := (tok.drop 1).toString
            let parts := body.splitOn "|"
            let yNz := parsePairs parts[0]!
            let lam := parseInts parts[1]!
            if lam.size != 12 then return false
            if yNz.isEmpty && lam.all (· == 0) then return false
            let mut rA := Array.replicate sd.nC (0 : Int)
            let mut yArr := Array.replicate sd.nVars (0 : Int)
            for (o, yv) in yNz do
              yArr := yArr.set! o (yArr[o]! + yv)
              let row ← match rowCache[o]! with
                | some r => pure r
                | none =>
                  let r := computeRowA sd o
                  rowCache := rowCache.set! o (some r)
                  pure r
              for (j, aoj) in row do
                rA := rA.set! j (rA[j]! + yv * aoj)
            let mut cTerm : Int := 0
            for j in [:sd.nC] do
              let v := rA[j]!
              let av := if v ≥ 0 then v else -v
              cTerm := cTerm + av * sd.Bc[j]!
            let mut constTerm : Int := 0
            for wi in [:12] do
              constTerm := constTerm - lam[wi]! * Int.ofNat nw[wi + 2]!
            let mut xTerm : Int := 0
            for o in [:sd.nVars] do
              let w := sd.wts[o]!
              let lTerm := if 2 ≤ w && w ≤ 13 then lam[w - 2]! * sd.sizes[o]! else 0
              let co := -yArr[o]! + lTerm
              if co > 0 then xTerm := xTerm + co * ub[o]!
              else if co < 0 then xTerm := xTerm + co * lb[o]!
            if cTerm + xTerm + constTerm ≥ 0 then return false
            totLeaves := totLeaves + 1
          else
            return false
      if pos != toks.size then return false
  return totLeaves == expectedLeaves

end C37aV4.Deg14SubgroupFarkasCore
