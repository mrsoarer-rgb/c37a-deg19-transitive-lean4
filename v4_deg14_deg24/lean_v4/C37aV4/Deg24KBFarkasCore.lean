/-
  C37aV4.Deg24KBFarkasCore — Standalone Zero-Mathlib Krawtchouk-Boosted Bounded Z-Farkas Verifier
  for (n = 24, d = 7) Imprimitive Wreath Families (S_m wr H_k).
  Verifies every leaf against:
    (1) Exact integer matrix A rebuilt independently from (m, k, H_gens)
    (2) Universal Boolean bound |c_j| <= 2^{max(0, wt(j)-1)}
    (3) Nonnegative multipliers on the 14 certified Krawtchouk bounds from C37aV4.Deg24KrawtchoukBounds
    (4) Strict integer contradiction: c_term + x_term + const_term < 0.
-/

import C37aV4.Deg24KrawtchoukBounds

namespace C37aV4.Deg24KBFarkasCore

open C37aV4.Deg24KrawtchoukBounds

def genGroup (k : Nat) (gens : List (Array Nat)) : Array (Array Nat) := Id.run do
  let idP := Array.ofFn (n := k) (fun i => i.val)
  let mut grp : Array (Array Nat) := #[idP]
  let mut idx := 0
  while idx < grp.size do
    let g := grp[idx]!
    idx := idx + 1
    for gen in gens do
      let ng := Array.ofFn (n := k) (fun i => g[gen[i.val]!]!)
      if !grp.contains ng then
        grp := grp.push ng
  return grp

def powNat (b e : Nat) : Nat :=
  match e with
  | 0 => 1
  | e' + 1 => b * powNat b e'

def decodeTuple (m k x : Nat) : Array Nat := Id.run do
  let base := m + 1
  let mut v := x
  let mut r := Array.replicate k 0
  for i in [:k] do
    r := r.set! i (v % base)
    v := v / base
  return r

/-- Fast BFS orbit builder on {0..m}^k (works smoothly even for m=2, k=12 -> 531,441 states!). -/
structure WreathData where
  m : Nat
  k : Nat
  nOrbs : Nat
  nC : Nat
  reps : Array (Array Nat)
  wts : Array Nat
  sizes24 : Array Int
  Bc : Array Int
  lowVecs : Array (Array (Array Nat))

def buildWreathData (m k : Nat) (gens : List (Array Nat)) : WreathData := Id.run do
  let base := m + 1
  let nVec := powNat base k
  let k1 := k / 2
  let k2 := k - k1
  let b1 := powNat base k1
  let b2 := powNat base k2
  let mut pows := Array.replicate k 1
  for i in [1:k] do pows := pows.set! i (pows[i - 1]! * base)
  let mut tabs : Array (Array Nat × Array Nat) := #[]
  for gen in gens do
    let mut lo := Array.replicate b1 0
    for x in [:b1] do
      let mut t := x; let mut v := 0
      for i in [:k1] do
        let d := t % base; t := t / base
        if d > 0 then v := v + d * pows[gen[i]!]!
      lo := lo.set! x v
    let mut hi := Array.replicate b2 0
    for x in [:b2] do
      let mut t := x; let mut v := 0
      for i in [:k2] do
        let d := t % base; t := t / base
        if d > 0 then v := v + d * pows[gen[k1 + i]!]!
      hi := hi.set! x v
    tabs := tabs.push (lo, hi)
  let mut oidArr := Array.replicate nVec (-1 : Int)
  let mut orbs : Array (Array Nat) := #[]
  for s in [:nVec] do
    if oidArr[s]! == -1 then
      let oid := Int.ofNat orbs.size
      oidArr := oidArr.set! s oid
      let mut bfs : Array Nat := #[s]
      let mut idx := 0
      while idx < bfs.size do
        let u := bfs[idx]!; idx := idx + 1
        let ulo := u % b1; let uhi := u / b1
        for (lo, hi) in tabs do
          let v := lo[ulo]! + hi[uhi]!
          if oidArr[v]! == -1 then
            oidArr := oidArr.set! v oid
            bfs := bfs.push v
      orbs := orbs.push bfs
  let nOrbs := orbs.size
  let reps := orbs.map (fun o => decodeTuple m k o[0]!)
  let wts := reps.map (fun r => r.foldl (· + ·) 0)
  let mut sizes24 := Array.replicate nOrbs (0 : Int)
  for o in [:nOrbs] do
    let mut p := orbs[o]!.size
    let r := reps[o]!
    for b in [:k] do p := p * binom m r[b]!
    sizes24 := sizes24.set! o (Int.ofNat p)
  let mut lowOrbs : Array Nat := #[]
  for o in [:nOrbs] do
    if wts[o]! ≤ 7 then lowOrbs := lowOrbs.push o
  let nC := lowOrbs.size
  let Bc := lowOrbs.map (fun oid =>
    let w := wts[oid]!
    Int.ofNat (powNat 2 (if w > 0 then w - 1 else 0)))
  let lowVecs := lowOrbs.map (fun oid => orbs[oid]!.map (fun vi => decodeTuple m k vi))
  return { m, k, nOrbs, nC, reps, wts, sizes24, Bc, lowVecs }

def computeRowA (wd : WreathData) (o : Nat) : Array (Nat × Int) := Id.run do
  let ro := wd.reps[o]!
  let mut out : Array (Nat × Int) := #[]
  for j in [:wd.nC] do
    let mut s : Nat := 0
    for u in wd.lowVecs[j]! do
      let mut p : Nat := 1
      for b in [:wd.k] do
        let ub := u[b]!
        if ub > 0 then
          let c := binom ro[b]! ub
          if c == 0 then p := 0; break
          p := p * c
      s := s + p
    if s > 0 then out := out.push (j, Int.ofNat s)
  return out

def parseNat! (s : String) : Nat := s.toNat!
def parseInt! (s : String) : Int := s.toInt!

def parsePairs (s : String) : List (Nat × Int) :=
  if s.isEmpty then []
  else
    (s.splitOn ",").map (fun item =>
      match item.splitOn ":" with
      | [a, b] => (parseNat! a, parseInt! b)
      | _ => (0, 0))

/-- Verify a serialized flat prefix Krawtchouk-boosted Farkas tree string!
    Format: tokens separated by ';':
      "B<var>" -> branch on orbit <var> (0-branch then 1-branch)
      "L<yPairs>|<kbPairs>" -> leaf with sparse Y pairs "o:y,..." and KB pairs "idx:lam,..."
    Uses lazy row cache for A[o] so only rows actually touched by Y are ever computed! -/
def verifyKBTreeString (m k : Nat) (gens : List (Array Nat))
    (kbActive : Array (Nat × Bool × Int)) (expectedLeaves : Nat) (treeStr : String) : Bool := Id.run do
  -- First verify every active Krawtchouk bound against the certified table in Deg24KrawtchoukBounds!
  if !verifyAll14Bounds then return false
  for (wc, isLo, bnd) in kbActive do
    let okBnd := certifiedBounds.any (fun (cw, cisLo, cbnd, _) =>
      cw == wc && cisLo == isLo && (if isLo then bnd ≤ cbnd else bnd ≥ cbnd))
    if !okBnd then return false
  let wd := buildWreathData m k gens
  let toks := (treeStr.splitOn ";").toArray
  let mut pos : Nat := 0
  let mut leaves : Nat := 0
  let mut lb := wd.wts.map (fun w => if w == 1 then (1 : Int) else 0)
  let mut ub := wd.wts.map (fun w => if w == 0 then (0 : Int) else 1)
  let mut rowCache : Array (Option (Array (Nat × Int))) := Array.replicate wd.nOrbs none
  -- Iterative DFS stack: (state: 0=enter, 1=do_one_branch, 2=restore; var; oldLb; oldUb)
  let mut stack : Array (Nat × Nat × Int × Int) := #[(0, 0, 0, 0)]
  while !stack.isEmpty do
    let (st, v, ol, ou) := stack.back!
    stack := stack.pop
    if st == 2 then
      lb := lb.set! v ol
      ub := ub.set! v ou
    else if st == 1 then
      lb := lb.set! v 1
      ub := ub.set! v 1
      stack := stack.push (2, v, ol, ou)
      stack := stack.push (0, 0, 0, 0)
    else
      if pos >= toks.size then return false
      let tok := toks[pos]!
      pos := pos + 1
      if tok.startsWith "B" then
        let bv := parseNat! ((tok.drop 1).toString)
        let curL := lb[bv]!; let curU := ub[bv]!
        lb := lb.set! bv 0; ub := ub.set! bv 0
        stack := stack.push (1, bv, curL, curU)
        stack := stack.push (0, 0, 0, 0)
      else if tok.startsWith "L" then
        let body := (tok.drop 1).toString
        let parts := body.splitOn "|"
        let yNz := parsePairs parts[0]!
        let kbNz := if parts.length > 1 then parsePairs parts[1]! else []
        if yNz.isEmpty && kbNz.isEmpty then return false
        -- Compute rA = Y^T A and Y_arr
        let mut rA := Array.replicate wd.nC (0 : Int)
        let mut yArr := Array.replicate wd.nOrbs (0 : Int)
        for (o, yv) in yNz do
          yArr := yArr.set! o (yArr[o]! + yv)
          let row ← match rowCache[o]! with
            | some r => pure r
            | none =>
              let r := computeRowA wd o
              rowCache := rowCache.set! o (some r)
              pure r
          for (j, aoj) in row do
            rA := rA.set! j (rA[j]! + yv * aoj)
        let mut cTerm : Int := 0
        for j in [:wd.nC] do
          let v := rA[j]!
          let av := if v ≥ 0 then v else -v
          cTerm := cTerm + av * wd.Bc[j]!
        let mut wDelta := Array.replicate 25 (0 : Int)
        let mut constTerm : Int := 0
        for (kidx, lv) in kbNz do
          if lv < 0 then return false
          let (wc, isLo, bnd) := kbActive[kidx]!
          if isLo then
            wDelta := wDelta.set! wc (wDelta[wc]! + lv)
            constTerm := constTerm - lv * bnd
          else
            wDelta := wDelta.set! wc (wDelta[wc]! - lv)
            constTerm := constTerm + lv * bnd
        let mut xTerm : Int := 0
        for o in [:wd.nOrbs] do
          let co := -yArr[o]! + wDelta[wd.wts[o]!]! * wd.sizes24[o]!
          if co > 0 then xTerm := xTerm + co * ub[o]!
          else if co < 0 then xTerm := xTerm + co * lb[o]!
        if cTerm + xTerm + constTerm ≥ 0 then return false
        leaves := leaves + 1
      else
        return false
  return pos == toks.size && leaves == expectedLeaves

end C37aV4.Deg24KBFarkasCore
