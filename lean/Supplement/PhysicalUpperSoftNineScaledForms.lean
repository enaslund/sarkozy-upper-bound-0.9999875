module

public import Supplement.PhysicalUpperSoftNineScaledRepair
public import Supplement.PhysicalUpperSoftNineSignedRepair

/-! Rational bounds for the physical centered and marginal rates, with the
actual cross-matrix coefficients for each of the three softened states. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.SpectralC Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.Extraction

def cRate (k : Fin 3) (soft : Bool) : ℚ := if soft then ![7,8,6] k else 4.002
def mRate (k : Fin 3) : ℚ := ![9,13,2] k
def leadPrice (k : Fin 3) (soft : Bool) : ℚ := if soft then 4+cap k false+cap k true else 4
def normFloor : ℚ := 499999/500000

theorem scaled_centered {p : ℕ} (hp : 2^47 ≤ p) (k : Fin 3) (soft : Bool) :
    let t := if soft then newTraceTable k else oldTraceTable k
    let n := if soft then newRestPrice k else oldRestPrice k
    centeredPrice p k (leadPrice k soft:ℝ) n t ≤ (cRate k soft:ℝ)*rp p := by
  intro t n
  have cost : leadPrice k soft*(1+Frame.frameSlope k*radiusMax)+n*radiusMax ≤ cRate k soft*normFloor :=
    by cases soft <;> fin_cases k <;> decide +kernel
  have hc := (Rat.cast_le (K:=ℝ)).mpr cost
  have lead0 : 0 ≤ (leadPrice k soft:ℝ) := by exact_mod_cast (show 0 ≤ leadPrice k soft by cases soft <;> fin_cases k <;> decide +kernel)
  have c0 : 0 ≤ (cRate k soft:ℝ) := by exact_mod_cast (show 0 ≤ cRate k soft by cases soft <;> fin_cases k <;> decide +kernel)
  have nn := Nat.cast_nonneg (α:=ℝ) n
  have sl := Nat.cast_nonneg (α:=ℝ) (Frame.frameSlope k)
  have r0 := (Frame.radius hp).1
  have err : massError p t n ≤ 1/500000 := channel_errors hp k soft
  have z : (normFloor:ℝ) ≤ 1-massError p t n := by norm_num [normFloor] at *; linarith only [err]
  have zp : 0<1-massError p t n := by linarith only [err]
  have g := mul_le_mul_of_nonneg_left (exact_radius hp) sl
  have h := mul_le_mul_of_nonneg_left g lead0
  have h' := mul_le_mul_of_nonneg_left (exact_radius hp) nn
  push_cast at hc
  have b : (leadPrice k soft:ℝ)*(1+(Frame.frameSlope k:ℝ)*rp p)+(n:ℝ)*rp p ≤ (cRate k soft:ℝ)*(normFloor:ℝ) := by
    linarith only [hc,h,h']
  unfold centeredPrice
  rw [div_le_iff₀ zp,div_eq_mul_inv,←Sarkozy.SpectralD.rp_sq]
  nlinarith only [mul_le_mul_of_nonneg_right b r0,mul_le_mul_of_nonneg_left z (mul_nonneg c0 r0)]

theorem scaled_marginal {p : ℕ} (hp : 2^47 ≤ p) (k : Fin 3) :
    marginalPrice p (newTraceTable k) (newRestPrice k) ≤ (mRate k:ℝ)*rp p := by
  let n := newRestPrice k
  let t := newTraceTable k
  have price : t.2.2+n*radiusMax ≤ mRate k*normFloor := by fin_cases k <;> decide +kernel
  have paid := (Rat.cast_le (K:=ℝ)).mpr price
  push_cast at paid
  have m0 : 0 ≤ (mRate k:ℝ) := by exact_mod_cast (show 0 ≤ mRate k by fin_cases k <;> decide +kernel)
  have r0 := (Frame.radius hp).1
  have err : massError p t n ≤ 1/500000 := channel_errors hp k true
  have z : (normFloor:ℝ) ≤ 1-massError p t n := by norm_num [normFloor]; linarith only [err]
  have zp : 0<1-massError p t n := by linarith only [err]
  have h := mul_le_mul_of_nonneg_left (exact_radius hp) (Nat.cast_nonneg (α:=ℝ) n)
  have b : (t.2.2:ℝ)+(n:ℝ)*rp p ≤ (mRate k:ℝ)*(normFloor:ℝ) := by linarith only [paid,h]
  unfold marginalPrice marginalError
  rw [div_le_iff₀ zp,div_eq_mul_inv,←Sarkozy.SpectralD.rp_sq]
  change (t.2.2:ℝ)*rp p+(n:ℝ)*(rp p)^2 ≤ (mRate k:ℝ)*rp p*(1-massError p t n)
  nlinarith only [mul_le_mul_of_nonneg_right b r0,mul_le_mul_of_nonneg_left z (mul_nonneg m0 r0)]

def errorFactor (k : Fin 3) (soft : Bool) : ℚ :=
  let t := if soft then newTraceTable k else oldTraceTable k
  let n := if soft then newRestPrice k else oldRestPrice k
  n+massFactor t n*cRate k soft+(if soft then 2*repairRate k*(cRate k true+mRate k) else 0)

private theorem norm_error {p : ℕ} (hp : 2^47 ≤ p) (k : Fin 3) (soft : Bool) :
    let t := if soft then newTraceTable k else oldTraceTable k
    let n := if soft then newRestPrice k else oldRestPrice k
    (n/p:ℝ)+massError p t n*centeredPrice p k (leadPrice k soft:ℝ) n t ≤
      ((n+massFactor t n*cRate k soft:ℚ):ℝ)*(rp p)^2 := by
  intro t n
  have h := scaled_centered hp k soft
  have mt : 0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ massFactor t n := by cases soft <;> fin_cases k <;> decide +kernel
  have cn : 0 ≤ (leadPrice k soft:ℝ) := by exact_mod_cast (show 0 ≤ leadPrice k soft by cases soft <;> fin_cases k <;> decide +kernel)
  have mf : 0 ≤ (massFactor t n:ℝ) := by exact_mod_cast mt.2.2
  have r0 := (Frame.radius hp).1
  have den := channel_errors hp k soft
  have zp : 0<1-massError p t n := by linarith only [den]
  have cp : 0 ≤ centeredPrice p k (leadPrice k soft:ℝ) n t := by unfold centeredPrice; positivity
  have m := mul_le_mul (scaled_mass hp t n mt.1) h cp (mul_nonneg mf r0)
  push_cast
  rw [div_eq_mul_inv,←Sarkozy.SpectralD.rp_sq]
  nlinarith only [m]

theorem scaled_errors {p : ℕ} [Fact p.Prime] {k : Fin 3} (hp : 2^47 ≤ p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (changed : upperFate (ordinary (st k) φ)=.changed) :
    oldErrorPrice p k ≤ (errorFactor k false:ℝ)*(rp p)^2 ∧
    newErrorPrice p k (physicalFixSize hp w hn hn₂ φ) ≤ (errorFactor k true:ℝ)*(rp p)^2 := by
  let c := rawCenteredPrice p k
  let u := marginalPrice p (newTraceTable k) (newRestPrice k)
  have a := norm_error hp k false
  have b := norm_error hp k true
  have old : (leadPrice k false:ℝ) = 4 := by norm_num [leadPrice]
  have new : (leadPrice k true:ℝ) = 4+(cap k false:ℝ)+(cap k true:ℝ) := by simp [leadPrice]
  simp only [Bool.false_eq_true,ite_false] at a
  simp only [ite_true] at b
  rw [old] at a
  rw [new] at b
  have newBound := scaled_centered hp k true
  simp only [ite_true,new] at newBound
  have ub := scaled_marginal hp k
  have r0 := (Frame.radius hp).1
  have fr : 0 ≤ (repairRate k:ℝ) := by exact_mod_cast (show 0 ≤ repairRate k by fin_cases k <;> decide +kernel)
  have c0 : 0 ≤ c+u := by
    have D := (physical_normalized_bounds hp h3 (weilBound_of_target w p (by omega)) h4 hn φ changed).2
    have err : massError p (newTraceTable k) (newRestPrice k) ≤ 1/500000 := channel_errors hp k true
    have zp : 0<1-massError p (newTraceTable k) (newRestPrice k) := by linarith
    have ha : 0 ≤ (cap k false:ℝ) := by exact_mod_cast (cap_pos k false).le
    have hb : 0 ≤ (cap k true:ℝ) := by exact_mod_cast (cap_pos k true).le
    exact add_nonneg (by dsimp [c,rawCenteredPrice,centeredPrice]; positivity) ((nrm_nonneg ..).trans D.2.2.1)
  have term := mul_le_mul (scaled_fix hp h3 w h4 hn hn₂ φ changed)
    (add_le_add newBound ub) c0 (mul_nonneg fr r0)
  constructor
  · simpa [errorFactor,oldErrorPrice,oldCenteredPrice] using a
  · unfold errorFactor newErrorPrice
    simp only [ite_true,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] at b ⊢
    nlinarith only [b,term]

def printedPrice (k : Fin 3) (skew : Bool) : ℚ :=
  if skew then perSkew k.castSucc else perSym k.castSucc

private theorem printed_gate (k : Fin 3) (skew : Bool) :
    cap k skew*(1+Frame.frameSlope k*radiusMax)+
      ((if skew then 0 else errorFactor k false)+errorFactor k true)*radiusMax ≤
      printedPrice k skew*(99997/100000) := by cases skew <;> fin_cases k <;> decide +kernel

theorem physical_operator_price {p : ℕ} [Fact p.Prime] {k : Fin 3} (hp : 2^47 ≤ p)
    (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (changed : upperFate (ordinary (st k) φ)=.changed) (skew : Bool) :
    rp p*(cap k skew:ℝ)*(1+(Frame.frameSlope k:ℝ)*rp p)+
      (if skew then 0 else oldErrorPrice p k)+newErrorPrice p k (physicalFixSize hp w hn hn₂ φ) ≤
      (printedPrice k skew:ℝ)*rp p*oldFloor p k := by
  have r0 := (Frame.radius hp).1
  have d : (99997/100000:ℝ) ≤ oldFloor p k := (floor_range hp k false).1
  have E := scaled_errors hp h3 w h4 hn hn₂ φ changed
  let v : ℚ := (if skew then 0 else errorFactor k false)+errorFactor k true
  have err : (if skew then 0 else oldErrorPrice p k)+newErrorPrice p k (physicalFixSize hp w hn hn₂ φ) ≤ (v:ℝ)*(rp p)^2 := by
    cases skew
    · simpa only [v,Bool.false_eq_true,ite_false,Rat.cast_add,add_mul] using add_le_add E.1 E.2
    · simpa only [v,ite_true,zero_add] using E.2
  have pv : 0 ≤ (v:ℝ) := by exact_mod_cast (show 0 ≤ v by cases skew <;> fin_cases k <;> decide +kernel)
  have pp : 0 ≤ (printedPrice k skew:ℝ) := by exact_mod_cast (show 0 ≤ printedPrice k skew by cases skew <;> fin_cases k <;> decide +kernel)
  have cp : 0 ≤ (cap k skew:ℝ) := by exact_mod_cast (cap_pos k skew).le
  have h : cap k skew*(1+Frame.frameSlope k*radiusMax)+v*radiusMax ≤ printedPrice k skew*(99997/100000) := printed_gate k skew
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at h'
  have u := mul_le_mul_of_nonneg_left (exact_radius hp) (mul_nonneg cp (Nat.cast_nonneg (α:=ℝ) (Frame.frameSlope k)))
  have z := mul_le_mul_of_nonneg_left (exact_radius hp) pv
  have b : (cap k skew:ℝ)*(1+(Frame.frameSlope k:ℝ)*rp p)+(v:ℝ)*rp p ≤ (printedPrice k skew:ℝ)*(99997/100000) :=
    by linarith only [h',u,z]
  nlinarith only [mul_le_mul_of_nonneg_right b r0,mul_le_mul_of_nonneg_left d (mul_nonneg pp r0),err]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
