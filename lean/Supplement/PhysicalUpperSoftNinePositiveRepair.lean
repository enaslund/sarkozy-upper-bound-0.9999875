module

public import Supplement.PhysicalUpperSoftNineContraction
public import Supplement.PhysicalUpperSoftNineNeumannPrices
public import Supplement.PhysicalUpperSoftNineCorrected

/-! The raw law of each of the sixteen softened records admits a positive
translation-invariant correction with both complete original half marginals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.UpperComparison Sarkozy.Extraction

private theorem ratio_deficit {a b U : ℝ} (hb : 0<b) (h : |a-b| ≤ U*b) : |a/b-1| ≤ U := by
  rw [show a/b-1=(a-b)/b by field_simp,abs_div,abs_of_pos hb,div_le_iff₀ hb]
  exact h

theorem residual_of_deficits {X : Type*} [Fintype X] (ν : FiniteLaw (X × X)) (m : FiniteLaw X) {U ρ : ℝ}
    (u0 : 0 ≤ U) (r0 : 0 ≤ ρ)
    (hd : ∀ x,|m.weight x-mX ν x| ≤ U*mX ν x ∧ |m.weight x-mY ν x| ≤ U*mY ν x) :
    LE.residualCap ν m ρ ≤ (1+ρ)*U := by
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ 1+ρ)
  exact max_le (Sarkozy.Cuts.nrm_le_of_abs_le _ u0 (fun x => ratio_deficit (resX_pos ν x) (hd x.1).1))
    (Sarkozy.Cuts.nrm_le_of_abs_le _ u0 (fun x => ratio_deficit (resY_pos ν x) (hd x.1).2))

theorem neumann_gate {K U ρ e : ℝ} (bounds : (0 ≤ U ∧ U ≤ 1/1000) ∧
    (0 ≤ K ∧ K ≤ 1000) ∧ (0 ≤ ρ ∧ ρ ≤ 1/100000)) (cap : e ≤ (1+ρ)*U) :
    2*denseFN 1 U K ρ e<1 := by
  obtain ⟨⟨u0,u1⟩,⟨k0,k1⟩,r0,r1⟩ := bounds
  have er := cap.trans (mul_le_mul (show 1+ρ ≤ 1+1/100000 by linarith only [r1]) u1 u0 (by norm_num))
  have den := pow_le_pow_left₀ r0 r1 2
  have pos : 0<1-ρ^2 := by linarith only [den]
  have cost := mul_le_mul k1 r1 r0 (by norm_num)
  have pay := (mul_le_mul_of_nonneg_left er (mul_nonneg k0 r0)).trans
    (mul_le_mul_of_nonneg_right cost (by norm_num))
  have tail : K*ρ*e/(1-ρ^2) ≤ 1/1000 :=
    (div_le_iff₀ pos).mpr (by linarith only [pay,den])
  norm_num [denseFN] at *
  linarith only [u1,tail]

variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

noncomputable def physical_invariant_estimates (hp : 2^47 ≤ p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (changed : upperFate (ordinary (st k) φ)=.changed) :
    LE.InvariantEstimates (rawPair hn φ w hp) (oldMarginal hn₂) := by
  have prices := repair_price_bounds hp k
  have diffs := physical_deficits hp h3 w h4 hn hn₂ φ changed
  exact {
    U := deficitPrice p k
    K := supPrice p k
    ρ := invPrice p k
    N := 1
    N_pos := le_rfl
    K_nonneg := prices.2.1.1
    ρ_nonneg := prices.2.2.1
    ρ_lt := prices.2.2.2.trans_lt (by norm_num)
    density_left := fun x => (diffs x).1
    density_right := fun y => (diffs y).2
    contract := physical_contraction hp h3 w h4 hn hn₂ φ changed
    density_sup := physical_joint_sup hp h3 w h4 hn hn₂ φ changed
    gate := neumann_gate prices (residual_of_deficits _ _ prices.1.1 prices.2.2.1 diffs) }

/-- A correction preserving both old full marginals, satisfying queries on its
support, and invariant under simultaneous translation, at the physical prices. -/
theorem physical_corrected_exists (hp : 2^47 ≤ p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (changed : upperFate (ordinary (st k) φ)=.changed) :
    let ν := rawPair hn φ w hp
    let m := oldMarginal hn₂
    ∃ P : CorrectedPair ν m (denseFN 1 (deficitPrice p k) (supPrice p k) (invPrice p k) (LE.residualCap ν m (invPrice p k))),
      ∀ l : Fin 2,P.component.law.map (fun y => half y l)=(graphLaw _ hn₂).map (fun y => half y l) := by
  obtain ⟨P⟩ := corrected_exists w hp hn hn₂ φ (physical_invariant_estimates hp h3 w h4 hn hn₂ φ changed)
  exact ⟨P,P.preserves_half⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
