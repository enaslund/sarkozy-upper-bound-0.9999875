module

public import Supplement.PhysicalUpperSoftNinePositiveRepair

/-! First-order bounds for the physical repair potential. Keeping the
contribution proportional to the reciprocal square root of the prime is
needed when comparing the two operators at their published prices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.UpperComparison Sarkozy.Extraction

def radiusMax : ℚ := 1/11800000
def pinFactor (c : ℕ × ℕ) : ℚ := c.1+c.2*radiusMax
def massFactor (t : ℚ × ℚ × ℚ) (n : ℕ) : ℚ := t.2.1+(t.1+n)*radiusMax
def floorFactor (k : Fin 3) (soft : Bool) : ℚ :=
  let c := if soft then newCap k else oldCap k
  let t := if soft then newTraceTable k else oldTraceTable k
  let n := if soft then newRestPrice k else oldRestPrice k
  pinFactor c+pinFactor (halfCap k)+massFactor t n
def deficitRate (k : Fin 3) : ℚ := ![108,91,33] k
def repairRate (k : Fin 3) : ℚ := ![218,184,67] k

theorem exact_radius {p : ℕ} (hp : 2^47 ≤ p) : rp p ≤ (radiusMax:ℝ) := by
  have hp' : (11800000:ℝ)^2 ≤ p := by exact_mod_cast (show 11800000^2 ≤ p by omega)
  change (Real.sqrt p)⁻¹ ≤ ((1/11800000:ℚ):ℝ)
  push_cast
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) ((Real.le_sqrt (by norm_num) (by positivity)).mpr hp')

theorem scaled_mass {p : ℕ} (hp : 2^47 ≤ p) (t : ℚ × ℚ × ℚ) (n : ℕ) (ht : 0 ≤ t.1) :
    massError p t n  ≤  (massFactor t n:ℝ)*rp p := by
  have r := Frame.radius hp
  have q := mul_le_mul_of_nonneg_right (exact_radius hp) r.1
  have c : 0 ≤ (t.1:ℝ)+(n:ℝ) := add_nonneg (by exact_mod_cast ht) (by positivity)
  unfold massError massFactor
  rw [div_eq_mul_inv,←Sarkozy.SpectralD.rp_sq]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left q c]

private theorem scaled_budget {p : ℕ} [Fact p.Prime] (hp : 2^47 ≤ p) (c : ℕ × ℕ) :
    budget p c  ≤  (pinFactor c:ℝ)*rp p := by
  rw [budget_eq,←Sarkozy.SpectralD.rp_sq]
  unfold pinFactor
  push_cast
  have h := mul_le_mul_of_nonneg_right (exact_radius hp) (Frame.radius hp).1
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) c.2)]

private theorem product_loss {a b e : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (e0 : 0 ≤ e) (b1 : b ≤ 1) :
    1-(1-a)*(1-b)*(1-e) ≤ a+b+e := by
  have ab := mul_le_mul (show 1-a ≤ 1 by linarith) (show 1-b ≤ 1 by linarith) (sub_nonneg.mpr b1) zero_le_one
  nlinarith only [mul_nonneg a0 b0,mul_le_mul_of_nonneg_right ab e0]

theorem scaled_floor_loss {p : ℕ} [Fact p.Prime] (hp : 2^47 ≤ p) (k : Fin 3) (soft : Bool) :
    1-(if soft then newFloor p k else oldFloor p k) ≤ (floorFactor k soft:ℝ)*rp p := by
  let c := if soft then newCap k else oldCap k
  let t := if soft then newTraceTable k else oldTraceTable k
  let n := if soft then newRestPrice k else oldRestPrice k
  have data : 0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ pinFactor c ≤ 61 ∧ pinFactor (halfCap k) ≤ 1 :=
    by cases soft <;> fin_cases k <;> decide +kernel
  have e : 0 ≤ massError p t n := by
    have h : 0 ≤ (t.1:ℝ) := by exact_mod_cast data.1
    have h' : 0 ≤ (t.2.1:ℝ) := by exact_mod_cast data.2.1
    have r := (Frame.radius hp).1
    unfold massError
    positivity
  have bnd (v : ℕ × ℕ) (vmax : pinFactor v ≤ 61) : 0 ≤ budget p v ∧ budget p v ≤ 1 := by
    have r := Frame.radius hp
    have x := scaled_budget hp v
    have a : (pinFactor v:ℝ) ≤ 61 := by exact_mod_cast vmax
    have b := mul_le_mul a r.2 r.1 (by norm_num : (0:ℝ) ≤ 61)
    have r0 := r.1
    exact ⟨by rw [budget_eq]; positivity,by linarith only [x,b]⟩
  obtain ⟨a0,_⟩ := bnd c data.2.2.1
  obtain ⟨b0,b1⟩ := bnd (halfCap k) (data.2.2.2.trans (by norm_num))
  have err := (product_loss a0 b0 e b1).trans (add_le_add (add_le_add (scaled_budget hp c)
    (scaled_budget hp (halfCap k))) (scaled_mass hp t n data.1))
  have out : 1-marginalFloor p k c t n ≤ ((pinFactor c+pinFactor (halfCap k)+massFactor t n:ℚ):ℝ)*rp p := by
    apply err.trans_eq
    push_cast
    ring
  cases soft <;> exact out

theorem scaled_deficit {p : ℕ} [Fact p.Prime] (hp : 2^47 ≤ p) (k : Fin 3) :
    deficitPrice p k  ≤  (deficitRate k:ℝ)*rp p := by
  have a : 99997/100000 ≤ oldFloor p k ∧ oldFloor p k ≤ 1 := floor_range hp k false
  have b : 99997/100000 ≤ newFloor p k ∧ newFloor p k ≤ 1 := floor_range hp k true
  have min' := mul_le_mul a.1 b.1 (by norm_num) (by linarith : 0 ≤ oldFloor p k)
  have pos : 0<oldFloor p k*newFloor p k := by linarith only [min']
  have h₀ : 1-oldFloor p k ≤ (floorFactor k false:ℝ)*rp p := scaled_floor_loss hp k false
  have h₁ : 1-newFloor p k ≤ (floorFactor k true:ℝ)*rp p := scaled_floor_loss hp k true
  have price : floorFactor k false+floorFactor k true ≤ deficitRate k*(99997/100000)^2 :=
    by fin_cases k <;> decide +kernel
  have p' : (floorFactor k false:ℝ)+(floorFactor k true:ℝ) ≤ (deficitRate k:ℝ)*(99997/100000)^2 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr price
    push_cast at h
    exact h
  have d0 : 0 ≤ (deficitRate k:ℝ) := by exact_mod_cast (show 0 ≤ deficitRate k by fin_cases k <;> decide +kernel)
  have dr := mul_nonneg d0 (Frame.radius hp).1
  unfold deficitPrice
  rw [←one_div,sub_le_iff_le_add,div_le_iff₀ pos]
  nlinarith only [h₀,h₁,mul_nonneg (sub_nonneg.mpr a.2) (sub_nonneg.mpr b.2),
    mul_le_mul_of_nonneg_right p' (Frame.radius hp).1,mul_le_mul_of_nonneg_left min' dr]

private theorem tail_small {K U ρ e : ℝ}
    (u0 : 0 ≤ U) (bounds : (0 ≤ K ∧ K ≤ 1000) ∧ (0 ≤ ρ ∧ ρ ≤ 1/100000))
    (he : e ≤ (1+ρ)*U) : denseFN 1 U K ρ e ≤ (2011/1000)*U := by
  obtain ⟨⟨k0,k1⟩,r0,r1⟩ := bounds
  have d := pow_le_pow_left₀ r0 r1 2
  have dp : 0<1-ρ^2 := by linarith only [d]
  have pay := mul_le_mul_of_nonneg_left he (mul_nonneg k0 r0)
  have h := mul_le_mul (mul_le_mul k1 r1 r0 (by norm_num))
    (show 1+ρ ≤ 1+1/100000 by linarith only [r1]) (by linarith) (by norm_num)
  have tail : K*ρ*e/(1-ρ^2) ≤ (11/1000)*U := by
    apply (div_le_iff₀ dp).mpr
    nlinarith only [u0,pay,mul_le_mul_of_nonneg_right h u0,mul_le_mul_of_nonneg_right d u0]
  norm_num [denseFN] at *
  linarith only [tail]

noncomputable abbrev physicalFixSize {p : ℕ} [Fact p.Prime] {k : Fin 3} (hp : 2^47 ≤ p) (w : Target.Weil)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) := denseFN 1 (deficitPrice p k) (supPrice p k) (invPrice p k)
      (LE.residualCap (rawPair hn φ w hp) (oldMarginal hn₂) (invPrice p k))

theorem scaled_fix {p : ℕ} [Fact p.Prime] {k : Fin 3} (hp : 2^47 ≤ p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (changed : upperFate (ordinary (st k) φ)=.changed) :
    physicalFixSize hp w hn hn₂ φ ≤ (repairRate k:ℝ)*rp p := by
  have prices := repair_price_bounds hp k
  have e := residual_of_deficits _ _ prices.1.1 prices.2.2.1
    (physical_deficits hp h3 w h4 hn hn₂ φ changed)
  have q : (2011/1000:ℚ)*deficitRate k ≤ repairRate k := by fin_cases k <;> decide +kernel
  have q' := (Rat.cast_le (K:=ℝ)).mpr q
  push_cast at q'
  apply (tail_small prices.1.1 prices.2 e).trans
  have h := mul_le_mul_of_nonneg_left (scaled_deficit hp k) (by norm_num : (0:ℝ) ≤ 2011/1000)
  nlinarith only [h,mul_le_mul_of_nonneg_right q' (Frame.radius hp).1]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
