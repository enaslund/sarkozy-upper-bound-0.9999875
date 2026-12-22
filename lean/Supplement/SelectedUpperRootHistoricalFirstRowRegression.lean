module

public import Supplement.SelectedUpperRootHistoricalFirstRow
public import Supplement.FourCycleElementary
public meta import Lean.Elab.Term
public meta import Lean.Data.Json

/-! Certificate 27.9 of v1 and `paper/Square_Difference_Review.pdf`, pp. 2–3.
Page 2 compares the assigned scalar prices at the first LL20 endpoint. Page 3
tests a different partition. Here each historical decimal comes from the
public anchor file. The inequality for the physical operator and its six
integer certificate tests is `HistoricalHigh.LL20_first_cap_of_six`. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh.FirstRowReview

open Sarkozy.UpperCapsPaper Sarkozy.UpperCapsPaper.StarPivot

open Lean Elab Term in
elab "firstLL20Decimals% " file:term : term => do
  let .lit (.strVal contents) ← elabTerm file (some (mkConst ``String))
    | throwError "expected root-cap anchor JSON"
  let rows ← ofExcept (Json.parse contents >>= (·.getObjVal? "LL20") >>= Json.getArr?)
  let some row := rows[2]? | throwError "missing LL20 first-band anchor"
  let arr : Array Json ← Lean.ofExcept row.getArr?
  let #[x, a, b, c] := arr | throwError "expected anchor and three prices"
  let decimal (j : Json) : TermElabM (ℕ × ℕ) := do
    let [whole, frac] := (← ofExcept j.getStr?).splitOn "." | throwError "expected a decimal coefficient"
    let some n := (whole ++ frac).toNat? | throwError "invalid decimal digits"
    return (n, 10^frac.length)
  return toExpr ((← ofExcept x.getNat?), ← decimal a, ← decimal b, ← decimal c)

/-- The three decimal prices are stored as exact numerator-denominator pairs. -/
def anchor : ℕ × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) := firstLL20Decimals%
  (include_str ".."/".."/"certificates"/"root_caps"/"data"/"anchors.json")

def price (x : ℕ × ℕ) : ℚ := (x.1 : ℚ) / x.2

def nonstarPrice {K : Type*} [Field K] [CharZero K] (r : K) : K :=
  (price anchor.2.1 : K)*r + (price anchor.2.2.1 : K)*r^2 + (price anchor.2.2.2 : K)*r^3

theorem anchor_eq : anchor.1=firstBand := by decide +kernel

open Finset Sarkozy.Labellings Sarkozy.SpectralD in
/-- At the disputed anchor the six integer tests bound the actual real and
complex nonstar operators by all three original decimals, with no rounding
to whole coefficients. The projective four-cycle theorem is proved in Lean. -/
theorem exact_nonstar_operators {blocks : List (List ℕ)} (pass : acceptsLL20Anchor 2 blocks = true)
    {p : ℕ} [Fact p.Prime] (hp : firstBand ≤ p) (W : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) Root.LL20.G).Nonempty) :
    let r := 1/Real.sqrt p
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp Root.LL20 hne)‖ ≤ r*nonstarPrice r ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL20.halfLaw hne).weight
      (Cx.nsKer (p:=p) Root.LL20))‖ ≤ r*nonstarPrice r := by
  intro r
  have h2 : LowInterpolation.cap .ll20 2 2 = price anchor.2.1 := by decide +kernel
  have h3 : LowInterpolation.cap .ll20 2 3 = price anchor.2.2.1 := by decide +kernel
  have h4 : LowInterpolation.cap .ll20 2 4 = price anchor.2.2.2 := by decide +kernel
  have endpoint : (ll20Row 2).1 = (firstBand:ℚ) := by decide +kernel
  have lower : ((ll20Row 2).1:ℝ) ≤ p := by rw [endpoint];exact_mod_cast hp
  have p2 : p ≠ 2 := by
    have : 2 < firstBand := by decide +kernel
    omega
  have H := LL20_exact_operator_of_six 2 pass W (DLK.fourCycleBound DLK.Incidence.fourCycle p2) lower
  have eq : (∑ k ∈ ({2,3,4}:Finset ℕ), (LowInterpolation.cap .ll20 2 k : ℝ)*r^k) = r*nonstarPrice r := by
    simp [h2,h3,h4,nonstarPrice]
    ring
  simp only [r,one_div] at eq ⊢
  exact ⟨H.1.trans_eq eq,H.2.trans_eq eq⟩

/-- The decimal polynomial is the v1 assigned `N_ns/r` at the endpoint. -/
theorem nonstar_at_endpoint :
    12714.55076 < nonstarPrice (1 / Real.sqrt firstBand) ∧
    nonstarPrice (1 / Real.sqrt firstBand) < 12714.55077 := by
  have lower : (12714.55076:ℚ) < nonstarPrice rLo := by decide +kernel
  have upper : nonstarPrice rHi < (12714.55077:ℚ) := by decide +kernel
  have monotone {a b : ℝ} (ha : 0≤a) (hab : a≤b) : nonstarPrice a ≤ nonstarPrice b := by
    unfold nonstarPrice
    have h (u : ℕ × ℕ) : (0:ℝ)≤(price u:ℝ) := by unfold price;positivity
    gcongr <;> apply h
  have cast_price (r : ℚ) : ((nonstarPrice r : ℚ) : ℝ)=nonstarPrice (r:ℝ) := by
    simp only [nonstarPrice,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_id]
  have hl := (Rat.cast_lt (K:=ℝ)).mpr lower
  have hu := (Rat.cast_lt (K:=ℝ)).mpr upper
  rw [cast_price] at hl hu
  constructor
  · exact (by exact_mod_cast hl : (12714.55076:ℝ)<nonstarPrice (rLo:ℝ)).trans_le
      (monotone (by norm_num [rLo]) rLo_le_firstBand)
  · exact (monotone (by positivity) firstBand_r_le).trans_lt (by exact_mod_cast hu)

/-- The degree order of v1, applied to the norm as well as the mean, gives
the reviewer's lower bound already in the numerator with collision omitted.
The other side is the corrected scalar ceiling read from the public band. -/
theorem first_row_discrepancy :
    (RecordInduction.UpperPrime.params 0 .root).B < 252265000 ∧
    258952464 < (normValue (1 / Real.sqrt firstBand) LL20_meanRows +
      nonstarPrice (1 / Real.sqrt firstBand))^2 := by
  refine ⟨by rw [LL20_first_stored_ceiling];norm_num, LL20_old_numerator ?_⟩
  linarith only [nonstar_at_endpoint.1]

/-- At the positive denominator gates of Certificate 27.9, adding the
assigned collision price `c = D_col/r`, the absolute mean price `z` and
the rounded spectral price `g` can only increase this recipe's output. -/
theorem printed_recipe_lower (z c g : ℝ) (hz : 0≤z) (hc : 0≤c) (hg : 0≤g) :
    let r := 1 / Real.sqrt firstBand
    let m := normValue r LL20_meanRows
    let n := nonstarPrice r
    let d := 1-2*z-r*n-r*c
    0<d → 0<1-g*r → 258952464 < ((m+n+c)/d)^2 / (1-g*r) := by
  intro r m n d hd hg1
  have hr : 0≤r := by dsimp [r];positivity
  have n0 : 0≤n := le_of_lt (lt_trans (by norm_num) nonstar_at_endpoint.1)
  have a0 : 0 ≤ m+n := add_nonneg (Real.sqrt_nonneg _) n0
  have d1 : d≤1 := by dsimp [d];linarith only [hz,mul_nonneg hr n0,mul_nonneg hr hc]
  have den := mul_le_of_le_one_right a0 d1
  have a : m+n ≤ (m+n+c)/d := (le_div_iff₀ hd).mpr (by linarith only [den,hc])
  have b : 1-g*r≤1 := sub_le_self _ (mul_nonneg hg hr)
  have sq := pow_le_pow_left₀ a0 a 2
  apply first_row_discrepancy.2.trans_le
  apply sq.trans
  exact (le_div_iff₀ hg1).mpr (mul_le_of_le_one_right (sq_nonneg _) b)

/-- With the saved norm permutation and the public first-band spectral
price, the corrected calculation stays below the printed ceiling throughout
the outward coincidence allowance. The assigned nonstar term uses all
three original decimals, as it does in the historical recipe above. -/
theorem corrected_recipe_upper (c : ℝ) (hc : 0 ≤ c) (hC : c ≤ 18.594798) :
    let r := 1 / Real.sqrt firstBand
    let m := normValue r LL20_normRows
    let n := nonstarPrice r
    let z := meanSum r LL20_meanRows
    let g : ℝ := (RecordInduction.UpperPrime.params 0 .root).g
    ((m+n+c)/(1-2*z*r^2-(n+c)*r))^2 / (1-g*r) < 252265000 := by
  intro r m n z g
  have hG : (RecordInduction.UpperPrime.params 0 .root).g ≤ 12846887531 / 1000000 := by decide +kernel
  exact LL20_first_cap (by dsimp [r];positivity) le_rfl
    (by change 0 ≤ nonstarPrice (1 / Real.sqrt firstBand);linarith only [nonstar_at_endpoint.1]) hc
    (by change nonstarPrice (1 / Real.sqrt firstBand) ≤ _;linarith only [nonstar_at_endpoint.2])
    (by linarith only [hC]) (by
      have h := (Rat.cast_le (K:=ℝ)).mpr hG
      norm_num [Rat.cast_div] at h ⊢
      exact h)

end Sarkozy.HistoricalHigh.FirstRowReview
