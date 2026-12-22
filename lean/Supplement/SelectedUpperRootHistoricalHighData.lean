module

public import Supplement.AnchorPrice

/-! The five high-prime nonstar grids use the same 48-bit leaf format as
the nineteen low grids. Import the archived high factors and even/odd sums
directly. The completed coefficient is rounded upward by integer division. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh

open Sarkozy.Supplement.AnchorPrice Sarkozy.UpperCapsPaper Sarkozy.UpperCapsPaper.HistoricalSums

def bits (j : Fin 5) := 52+2*j.val
def rootSize (j : Fin 5) := 2^(26+j.val)
def anchor (j : Fin 5) := (rootSize j)^2

structure Row where
  basis : Basis
  parity : List (ℕ × ℕ)
  deriving Inhabited

open Lean Elab Term in
elab "highNonstarRows% " file:term "," sums:term : term => do
  let literal (t : TSyntax `term) : TermElabM String := do
    let .lit (.strVal s) ← elabTerm t (some (mkConst ``String)) | throwError "expected a file literal"
    return s
  let ns ← ((← literal file).splitToList Char.isWhitespace |>.filter (!·.isEmpty)).mapM fun x => do
    let some n := x.toNat? | throwError "invalid high factor integer"
    return n
  let some (5 :: 36 :: 20 :: _ :: ints) := some ns | throwError "invalid high factor header"
  let data := ints.toArray
  unless data.size==5*161 do throwError "invalid high factor payload length"
  let json ← ofExcept (Json.parse (← literal sums))
  let floors ← ofExcept (json.getObjVal? "bits" >>= Json.getArr?)
  let book ← ofExcept (json.getObjVal? "tables" >>= Json.getArr?)
  unless floors.size==5 && book.size==5 do throwError "expected the five high anchors"
  let mut out := #[]
  for j in [:5] do
    let b := 52+2*j
    unless (← ofExcept (floors[j]!.getNat?))==b && data[j*161]! == b do throwError "invalid high anchor"
    let row := data.extract (j*161+1) ((j+1)*161)
    unless (row.extract 21 80 ++ row.extract 101 160).all (· == 0) do throwError "unexpected high factor outside a degree band"
    let bs := mkAppN (mkConst ``Basis.mk) #[toExpr (2^b:Nat),toExpr (row.extract 0 21).toList,toExpr (row.extract 80 101).toList]
    let pairs ← ofExcept (book[j]!.getArr?)
    unless pairs.size==3 do throwError "expected three sizes"
    let mut parity : Array (Nat × Nat) := #[]
    for t in pairs do
      let ns ← ofExcept t.getArr?
      unless ns.size==2 do throwError "expected a parity pair"
      let some e := (← ofExcept ns[0]!.getStr?).toNat? | throwError "invalid even sum"
      let some o := (← ofExcept ns[1]!.getStr?).toNat? | throwError "invalid odd sum"
      parity := parity.push (e,o)
    out := out.push (mkApp2 (mkConst ``Row.mk) bs (toExpr parity.toList))
  return ← Meta.mkListLit (mkConst ``Row) out.toList

def rows20 : List Row := highNonstarRows%
  (include_str ".."/".."/"certificates"/"high_roots"/"data"/"LL20_factors.txt"),
  (include_str ".."/".."/"certificates"/"high_roots"/"data"/"LL20_sums.json")

def rows22 : List Row := highNonstarRows%
  (include_str ".."/".."/"certificates"/"high_roots"/"data"/"LL22_factors.txt"),
  (include_str ".."/".."/"certificates"/"high_roots"/"data"/"LL22_sums.json")

def row (c : Cut) (j : Fin 5) : Row := (match c with | .ll20 => rows20 | .ll22 => rows22).getD j default

def n8 : Cut → ℕ | .ll20 => 12 | .ll22 => 0
def n10 : Cut → ℕ | .ll20 => 24 | .ll22 => 36

/-- Exact upward rounding with the same 256-bit square-root enclosure used
in the physical low-grid coefficient checker. -/
def upper (c : Cut) (j : Fin 5) (k : ℕ) : ℕ :=
  let q := anchor j
  let w := (row c j).parity.getD (k-2) (0,0)
  let a := errUpper q 8
  let b := errUpper q 10
  let num := (scale*w.1 + sqrtTwoUpper*w.2)*(scale+a)^(2*n8 c)*(scale+b)^(2*n10 c)*scale^k
  let den := scale*2^(96*(36-k))*(scale-a)^(2*n8 c)*(scale-b)^(2*n10 c+k)
  (num+den-1)/den

def entry (c : Cut) (j : Fin 5) (k : ℕ) : Entry :=
  let w := (row c j).parity.getD (k-2) (0,0)
  ⟨anchor j,k,w.1,w.2,upper c j k,1⟩

theorem coordinates (c : Cut) : ∀ (j : Fin 5), (row c j).basis.anchor=anchor j ∧
    2^52 ≤ anchor j ∧ (row c j).parity.length=3 := by cases c <;> decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem prices (c : Cut) : ∀ (j : Fin 5) (i : Fin 3), priceCheck (n8 c) (n10 c) (entry c j (i.val+2))=true := by
  cases c <;> decide +kernel

theorem upper_sound (c : Cut) (j : Fin 5) (i : Fin 3) :
    coefficient (n8 c) (n10 c) (entry c j (i.val+2)) ≤ upper c j (i.val+2) := by
  simpa only [entry,Nat.cast_one,div_one] using priceCheck_sound (prices c j i)

end Sarkozy.HistoricalHigh
