module

public import Supplement.HistoricalExecutable

/-! Standalone native replay of the archived tokens, leaf profiles and
integer prices. The companion proof identifies these data with the
original mathematical definitions on both physical graphs. -/
@[expose] public section
namespace Sarkozy.F3Kernel.Executable.Archive

namespace Record

def k (r : Nat) : Nat := Nat.land r 3 + 2
def xs (r : Nat) : Nat := Nat.land (Nat.shiftRight r 2) 16777215
def ys (r : Nat) : Nat := Nat.land (Nat.shiftRight r 26) 16777215
def cx (r : Nat) : Nat := Nat.land (Nat.shiftRight r 50) FULL36
def cy (r : Nat) : Nat := Nat.land (Nat.shiftRight r 86) FULL36
def order (r : Nat) : Nat := Nat.shiftRight r 122

end Record

def componentTable (G : Consts) (k : Nat) : Nat :=
  bif Nat.beq k 2 then G.SCC2 else bif Nat.beq k 3 then G.SCC3 else G.SCC4

def freeRows (G : Consts) (c : Cyl) : Nat := swar (Nat.xor G.EM (Nat.lor c.pm c.am))
def freeCols (G : Consts) (c : Cyl) : Nat := swar (Nat.xor G.ET (Nat.lor c.pt c.qt))

def leafExponent (ent fV fW eX eZ : Nat) : Nat :=
  2 * (ent - 1) + (fV + fW) + (eX + eZ)

def firstVertex (r : Nat) : Nat := Nat.land r 63

def signature (T u : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.shiftLeft u 6)) 127

def packedList : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, l => Nat.land l 63 :: packedList n (Nat.shiftRight l 6)

def rectangleMask (G : Consts) (V W : Nat) : Nat := Nat.land (Nat.land (V * REP63) LANE0 * W) G.EM

def entry (tbl p : Nat) := Nat.land (Nat.shiftRight tbl (2 * p)) 3

abbrev FactorIndex := Bool × Nat

structure Profile where
  exponent : Nat
  indices : List FactorIndex
  deriving DecidableEq

def integratedIndices (G : Consts) : Nat → Nat → Nat → List FactorIndex
  | 0, _, _ => []
  | n + 1, r, T =>
    (false, signature T (firstVertex r)) ::
      integratedIndices G n (Nat.shiftRight r 6) (T + adj64 G (firstVertex r))

def sideIndices (G : Consts) (C wl k hw : Nat) : Nat → Nat → Nat → List FactorIndex
  | 0, _, _ => []
  | n + 1, r, T =>
    if bit C (firstVertex r) then
      (true, signature T (firstVertex r)) ::
        sideIndices G C wl k hw n (Nat.shiftRight r 6) (T + adj64 G (firstVertex r))
    else integratedIndices G (n + 1) r (Executable.witSwitch G k wl hw T).2

def restOfOrder (n r : Nat) : Nat := Nat.shiftRight r (6*n)

def sideExponent (G : Consts) (C wl k hw n r T : Nat) : Nat :=
  (Executable.witSwitch G k wl hw (T + (((packedList n r).takeWhile (bit C)).map (adj64 G)).sum)).1

/-- A successful packed leaf check determines every input of the historical parity sum. -/
def decodeProfile (G : Consts) (c : Cyl) (rec k : Nat) : Option Profile := do
  let xs := Record.xs rec
  let ys := Record.ys rec
  let V ← vmask k xs 0
  let W ← vmask k ys 0
  let pat ← rectPat (Nat.land (rectangleMask G V W) c.pm) xs ys k (k * k) 0
  let hx := Executable.hSum (freeRows G c) k xs
  let hz := Executable.hSum (freeCols G c) k ys
  let rest := restOfOrder (36-k) (Record.order rec)
  let eX := sideExponent G (Record.cx rec) xs k hx (36-k) (Record.order rec) (freeRows G c)
  let eZ := sideExponent G (Record.cy rec) ys k hz (36-k) rest (freeCols G c)
  return ⟨leafExponent (entry (componentTable G k) pat) hx hz eX eZ,
    sideIndices G (Record.cx rec) xs k hx (36-k) (Record.order rec) (freeRows G c) ++
      sideIndices G (Record.cy rec) ys k hz (36-k) rest (freeCols G c)⟩

structure HistogramRow where
  size : Nat
  exponent : Nat
  packed : Nat
  deriving DecidableEq, Inhabited

/-- The low six bits of a packed row give its number of nonzero multiplicities.
Each following fourteen-bit block holds the original factor index and its count. -/
def unpackGroups : Nat → Nat → List (FactorIndex × Nat)
  | 0, _ => []
  | n + 1, data =>
    let ix := Nat.land data 127
    let factor := if 80 ≤ ix then (true, ix-80) else (false, ix)
    (factor, Nat.land (Nat.shiftRight data 7) 127) ::
      unpackGroups n (Nat.shiftRight data 14)

def HistogramRow.groups (row : HistogramRow) : List (FactorIndex × Nat) :=
  unpackGroups (Nat.land row.packed 63) (Nat.shiftRight row.packed 6)

def HistogramRow.expand (row : HistogramRow) : Nat × Profile :=
  (row.size, ⟨row.exponent, row.groups.flatMap (fun g => List.replicate g.2 g.1)⟩)

/-- Multiplicities as base-128 digits. A witness uses at most 68 factors. -/
def bagCode : List Nat → Nat
  | [] => 0
  | n :: ns => 128^n + bagCode ns

def factorDigit (i : FactorIndex) : Nat := 2*i.2 + i.1.toNat

def indexBag (xs : List FactorIndex) : Sum Nat (List FactorIndex) :=
  if xs.length < 128 then .inl (bagCode (xs.map factorDigit)) else .inr xs

def profileKey (v : Nat × Profile) : Nat × Nat × Sum Nat (List FactorIndex) :=
  (v.1, v.2.exponent, indexBag v.2.indices)

def consume (G : Consts) (s : St) (t : Nat) (rows : List HistogramRow) : Option (List HistogramRow) :=
  if Nat.land t 3 = 2 then
    match s.cur, rows with
    | some c, x::xs =>
      let r := Nat.shiftRight t 2
      let k := Record.k r
      match decodeProfile G c r k with
      | some p => if profileKey (k,p) = profileKey x.expand then some xs else none
      | none => none
    | _,_ => none
  else some rows

def checkSegment (G : Consts) : List Nat → St → List HistogramRow → Option St
  | [],s,rows => if rows.isEmpty then some s else none
  | t::ts,s,rows => do
      let next ← step G s t
      let tail ← consume G s t rows
      checkSegment G ts next tail

def groupProduct (base : Bool → Nat → Nat) (n : Nat) : Nat → Nat :=
  Executable.iterate (motive := fun _ => Nat → Nat) (fun _ => 1)
    (fun _ ih data =>
      let ix := Nat.land data 127
      let b := bif Nat.ble 80 ix then base true (Nat.sub ix 80) else base false ix
      Nat.mul (Nat.pow b (Nat.land (Nat.shiftRight data 7) 127)) (ih (Nat.shiftRight data 14))) n

def HistogramRow.numerator (base : Bool → Nat → Nat) (row : HistogramRow) : Nat :=
  2^(row.exponent / 2) * groupProduct base (Nat.land row.packed 63) (Nat.shiftRight row.packed 6)

end Sarkozy.F3Kernel.Executable.Archive

