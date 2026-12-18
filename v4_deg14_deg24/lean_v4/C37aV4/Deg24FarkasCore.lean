/-
  C37aV4.Deg24FarkasCore — Standalone Zero-Mathlib Exact Integer Farkas Engine for (n = 24, d = 7)
  Proves: If `verifyTree A wts tree = true`, then NO integer multilinear vector c : Array Int
  with x = A * c satisfies x[o] in {0, 1}, x[wt=0] = 0, x[wt=1] = 1.
-/

namespace C37aV4.Deg24FarkasCore

inductive FarkasTree where
  | leaf (yNz : List (Nat × Int))
  | branch (var : Nat) (zeroBranch : FarkasTree) (oneBranch : FarkasTree)

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Verify a single exact integer Farkas leaf:
    (1) Nonempty dual vector yNz
    (2) For every column j < nC, sum_{(o, y) in yNz} y * A[o][j] == 0
    (3) sum_{(o, y) in yNz} (if y > 0 then y * ub[o] else y * lb[o]) < 0 -/
def checkLeaf (A : Array (Array Int)) (nC : Nat) (lb ub : Array Int) (yNz : List (Nat × Int)) : Bool :=
  if yNz.isEmpty then false
  else
    let orthoOk := (List.range nC).all (fun j =>
      let s := yNz.foldl (fun acc (o, y) => acc + y * (A[o]!)[j]!) 0
      s == 0)
    if !orthoOk then false
    else
      let rhs := yNz.foldl (fun acc (o, y) =>
        if y > 0 then acc + y * ub[o]!
        else if y < 0 then acc + y * lb[o]!
        else acc) 0
      rhs < 0

partial def checkTreeRec (A : Array (Array Int)) (nC : Nat) (lb ub : Array Int) : FarkasTree → Bool
  | .leaf yNz => checkLeaf A nC lb ub yNz
  | .branch v z o =>
    let lb0 := lb.set! v 0
    let ub0 := ub.set! v 0
    if !checkTreeRec A nC lb0 ub0 z then false
    else
      let lb1 := lb.set! v 1
      let ub1 := ub.set! v 1
      checkTreeRec A nC lb1 ub1 o

def verifyWreathCert (A : Array (Array Int)) (wts : Array Nat) (nC : Nat) (tree : FarkasTree) : Bool :=
    let lb := wts.map (fun w => if w == 1 then (1 : Int) else 0)
  let ub := wts.map (fun w => if w == 0 then (0 : Int) else 1)
  checkTreeRec A nC lb ub tree

/-- Independent builder of the exact integer monomial evaluation matrix A for S_m wr H_k (deg <= 7). -/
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

def allTuples (m k : Nat) : Array (Array Nat) := Id.run do
  let mut cur : Array (Array Nat) := #[#[]]
  for _ in [:k] do
    let mut nxt : Array (Array Nat) := #[]
    for t in cur do
      for v in [:m + 1] do
        nxt := nxt.push (t.push v)
    cur := nxt
  return cur

def tupleIdx (m : Nat) (t : Array Nat) : Nat :=
  t.foldl (fun acc v => acc * (m + 1) + v) 0

def buildWreathMatrix (m k : Nat) (gens : List (Array Nat)) : Array (Array Int) × Array Nat × Nat := Id.run do
  let H := genGroup k gens
  let allV := allTuples m k
  let nV := allV.size
  let mut oidArr := Array.replicate nV (0 : Int)
  for i in [:nV] do oidArr := oidArr.set! i (-1)
  let mut orbs : Array (Array Nat) := #[]
  for i in [:nV] do
    if oidArr[i]! == -1 then
      let oid := Int.ofNat orbs.size
      let v := allV[i]!
      let mut orb : Array Nat := #[]
      for g in H do
        let gv := Array.ofFn (n := k) (fun j => v[g[j.val]!]!)
        let gi := tupleIdx m gv
        if oidArr[gi]! == -1 then
          oidArr := oidArr.set! gi oid
          orb := orb.push gi
      orbs := orbs.push orb
  let nOrbs := orbs.size
  let reps := orbs.map (fun o => allV[o[0]!]!)
  let wts : Array Nat := reps.map (fun r => r.foldl (· + ·) 0)
  let mut lowOrbs : Array Nat := #[]
  for o in [:nOrbs] do
    if wts[o]! ≤ 7 then lowOrbs := lowOrbs.push o
  let nC := lowOrbs.size
  let mut A := Array.replicate nOrbs (Array.replicate nC (0 : Int))
  for j in [:nC] do
    let oid := lowOrbs[j]!
    let uList := orbs[oid]!.map (fun vi => allV[vi]!)
    for i in [:nOrbs] do
      if wts[i]! ≥ wts[oid]! then
        let r := reps[i]!
        let mut s : Int := 0
        for u in uList do
          let mut p : Nat := 1
          for b in [:k] do
            let ub := u[b]!
            if ub > 0 then
              p := p * binom r[b]! ub
          s := s + Int.ofNat p
        A := A.set! i (A[i]!.set! j s)
  return (A, wts, nC)

/-- Independent builder for symmetric-top wreaths S_m wr S_k (deg <= 7), e.g., S_2 wr S_12 and C_3 wr S_8. -/
def sortedTuplesGo (m start : Nat) : Nat → Array Nat → Array (Array Nat)
  | 0, acc => #[acc]
  | rem + 1, acc => Id.run do
    let mut out : Array (Array Nat) := #[]
    for v in [start:m + 1] do
      out := out ++ sortedTuplesGo m v rem (acc.push v)
    return out

def sortedTuples (m k : Nat) : Array (Array Nat) :=
  sortedTuplesGo m 0 k #[]

partial def evalSymGen (m v w rem mult : Nat) (uCnt av : Array Nat) (recV : Nat → Array Nat → Nat) : Nat :=
  if w ≥ m then
    if rem ≤ av[m]! then
      let c := binom av[m]! rem * (binom m v ^ rem)
      mult * c * recV (v - 1) (av.set! m (av[m]! - rem))
    else 0
  else Id.run do
    let lim := Nat.min rem av[w]!
    let mut tot := 0
    for take in [:lim + 1] do
      let c := binom av[w]! take * (binom w v ^ take)
      tot := tot + evalSymGen m v (w + 1) (rem - take) (mult * c) uCnt (av.set! w (av[w]! - take)) recV
    return tot

partial def evalSymRecV (m : Nat) (uCnt : Array Nat) (v : Nat) (avail : Array Nat) : Nat :=
  if v == 0 then 1
  else
    let need := uCnt[v]!
    if need == 0 then evalSymRecV m uCnt (v - 1) avail
    else evalSymGen m v v need 1 uCnt avail (evalSymRecV m uCnt)

def evalSymHelper (m : Nat) (rCnt uCnt : Array Nat) : Nat :=
  evalSymRecV m uCnt m rCnt

def buildSymWreathMatrix (m k : Nat) : Array (Array Int) × Array Nat × Nat := Id.run do
  let reps := sortedTuples m k
  let nOrbs := reps.size
  let wts : Array Nat := reps.map (fun r => r.foldl (· + ·) 0)
  let rCnts := reps.map (fun r => Array.ofFn (n := m + 1) (fun v => r.foldl (fun a x => if x == v.val then a + 1 else a) 0))
  let mut lowOrbs : Array Nat := #[]
  for o in [:nOrbs] do
    if wts[o]! ≤ 7 then lowOrbs := lowOrbs.push o
  let nC := lowOrbs.size
  let mut A := Array.replicate nOrbs (Array.replicate nC (0 : Int))
  for j in [:nC] do
    let oid := lowOrbs[j]!
    let uc := rCnts[oid]!
    for i in [:nOrbs] do
      if wts[i]! ≥ wts[oid]! then
        A := A.set! i (A[i]!.set! j (Int.ofNat (evalSymHelper m rCnts[i]! uc)))
  return (A, wts, nC)


/-- Parse a single sparse leaf token "L<o1>:<y1>,<o2>:<y2>,..." into List (Nat × Int). -/
def parseLeafToken (tok : String) : List (Nat × Int) :=
  let body := (tok.drop 1).toString
  if body.isEmpty then []
  else (body.splitOn ",").filterMap (fun pair =>
    match pair.splitOn ":" with
    | [oStr, yStr] =>
      match oStr.toNat?, yStr.toInt? with
      | some o, some y => some (o, y)
      | _, _ => none
    | _ => none)

/-- Verify a serialized prefix-encoded exact integer Farkas tree directly from flat tokens.
    Returns (ok, nextIndex). -/
partial def checkFlatRec (A : Array (Array Int)) (nC : Nat) (toks : Array String) (idx : Nat) (lb ub : Array Int) : Bool × Nat :=
  if idx ≥ toks.size then (false, idx)
  else
    let tok := toks[idx]!
    if tok.startsWith "L" then
      (checkLeaf A nC lb ub (parseLeafToken tok), idx + 1)
    else if tok.startsWith "B" then
      match ((tok.drop 1).toString).toNat? with
      | none => (false, idx + 1)
      | some v =>
        let (ok0, idx1) := checkFlatRec A nC toks (idx + 1) (lb.set! v 0) (ub.set! v 0)
        if !ok0 then (false, idx1)
        else checkFlatRec A nC toks idx1 (lb.set! v 1) (ub.set! v 1)
    else (false, idx + 1)

def verifyFlatWreathCert (A : Array (Array Int)) (wts : Array Nat) (nC : Nat) (flatStr : String) : Bool :=
  let toks := (flatStr.splitOn ";").toArray
  let lb := wts.map (fun w => if w == 1 then (1 : Int) else 0)
  let ub := wts.map (fun w => if w == 0 then (0 : Int) else 1)
  let (ok, endIdx) := checkFlatRec A nC toks 0 lb ub
  ok && endIdx == toks.size

end C37aV4.Deg24FarkasCore
