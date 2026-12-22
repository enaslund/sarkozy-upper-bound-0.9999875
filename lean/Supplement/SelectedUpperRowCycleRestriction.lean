module

public import Supplement.SelectedUpperRowCycleCollision
public import Sarkozy.JointRows.Restrict

/-! Restriction of the six-cycle star to three distinct labels outside the middle triple. -/
@[expose] public section

open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.RowFoldE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows
  Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.Peyre

variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev productLaw (p : ℕ) [Fact p.Prime] :=
  blockLaw (fun _ : Fin 3 => FiniteLaw.uniform (ZMod p))

theorem product_weight (x : Fin 3 → ZMod p) : (productLaw p).weight x = (p:ℝ)⁻¹^3 := by
  simp [productLaw,blockLaw,FiniteLaw.uniform,ZMod.card]

theorem product_prob (M : Finset (ZMod p)) :
    prob (productLaw p) (fun x => x∈triples M) = ((triples M).card:ℝ)*(p:ℝ)⁻¹^3 := by
  unfold prob FiniteLaw.expect
  simp only [Peyre.ind,product_weight,mul_ite,mul_one,mul_zero,Finset.sum_ite_mem,
    univ_inter,sum_const,nsmul_eq_mul]

theorem product_mass (hp : 10^14 ≤ p) (W : WeilBound (ZMod p)) (M : Finset (ZMod p))
    (hM : M.card ≤ 6) :
    1-36*(√(p:ℝ))⁻¹^2 ≤ prob (productLaw p) (fun x => x∈triples M) := by
  let r := (√(p:ℝ))⁻¹
  have hr : r ≤ 1/10000000 := inv_sqrt_le hp
  have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ))) hr 2
  have hz : (M.card:ℝ) ≤ 6 := by exact_mod_cast hM
  have he : ePin p 3 M.card 0 ≤ 12*r^2 := by
    simp only [ePin,Nat.cast_zero,pow_zero,Nat.cast_ofNat,zero_div,zero_mul,add_zero,one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h := card_pinLab_ge W M (noPins p) (fun _ _ => Or.inl rfl)
    (fun _ _ h => False.elim (h rfl)) 0 (fun i => (pin_count i).le)
    (by rw [ZMod.card]; linarith : ePin (Fintype.card (ZMod p)) 3 M.card 0 < 1)
  simp only [ZMod.card,pin_count,pow_zero,mul_one,prod_const,card_univ,Fintype.card_fin,mul_pow] at h
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [product_prob]
  have hl : (1-ePin p 3 M.card 0)^3 ≤ ((triples M).card:ℝ)*(p:ℝ)⁻¹^3 := by
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hp0 _),mul_comm]
    exact h
  apply le_trans _ hl
  have ht : 0 ≤ 3-ePin p 3 M.card 0 := by linarith
  nlinarith [mul_nonneg (sq_nonneg (ePin p 3 M.card 0)) ht]

theorem product_pos (hp : 10^14 ≤ p) (W : WeilBound (ZMod p)) (M : Finset (ZMod p))
    (hM : M.card ≤ 6) : 0 < prob (productLaw p) (fun x => x∈triples M) := by
  have h1 := product_mass hp W M hM
  have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ))) (inv_sqrt_le hp) 2
  linarith

theorem referenceLaw (M : Finset (ZMod p)) (μ : FiniteLaw (Fin 3 → ZMod p))
    (hμ : ∀ x, μ.weight x = if x ∈ triples M then ((triples M).card:ℝ)⁻¹ else 0)
    (hp : 0 < prob (productLaw p) (fun x => x∈triples M)) :
    μ = condLaw (productLaw p) (fun x => x∈triples M) hp := by
  apply Peyre.law_ext
  intro x
  rw [hμ]
  exact (Coll.condLaw_weight_of_const _ _ (triples M) (fun _ => Iff.rfl)
    (fun _ _ _ _ => by rw [product_weight,product_weight]) hp x).symm

theorem restricted (hp : 10^14 ≤ p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (M : Finset (ZMod p)) (hM : M.card ≤ 3) (μ : FiniteLaw (Fin 3 → ZMod p))
    (hμ : ∀ x, μ.weight x = if x ∈ triples M then ((triples M).card:ℝ)⁻¹ else 0) :
    PerpBound μ (Coll.starKer sign) ((rho:ℝ)*(√(p:ℝ))⁻¹+(√(p:ℝ))⁻¹^2) := by
  let r := (√(p:ℝ))⁻¹
  let I := fun x => x∈triples M
  have hpI := product_pos hp W M (by omega)
  have hlow := product_mass hp W M (by omega)
  rw [referenceLaw M μ hμ hpI]
  intro f g hf hg
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr : r ≤ 1/10000000 := inv_sqrt_le hp
  have hr2 := pow_le_pow_left₀ hr0 hr 2
  have hprice : (rho:ℝ)*r/prob (productLaw p) I ≤ (rho:ℝ)*r+r^2 := by
    rw [div_le_iff₀ hpI]
    have hρ : (rho:ℝ) ≤ 3 := by norm_num [rho]
    have hρ0 : (0:ℝ) ≤ rho := by norm_num [rho]
    have hsmall : 36*((rho:ℝ)*r+r^2) ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_right hρ hr0]
    have h1 := mul_le_mul_of_nonneg_left hlow (add_nonneg (mul_nonneg hρ0 hr0) (sq_nonneg r))
    change (rho:ℝ)*r ≤ ((rho:ℝ)*r+r^2)*prob (productLaw p) I
    nlinarith only [h1,mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)]
  have h := Cuts.restriction_centred (productLaw p) (productLaw p) I I hpI hpI
    (Coll.starKer sign) (c:=(rho:ℝ)*r) (fun u v hu hv => by
      rw [← Restrict.kf_eq_kernelForm]
      exact unrestricted h3 u v hu hv) f g hf hg
  rw [Real.sqrt_mul_self hpI.le,← Restrict.kf_eq_kernelForm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice
    (FiveType.nrm_nonneg _ _)) (FiveType.nrm_nonneg _ _))

end Sarkozy.RecordInduction.UpperPrime.JointRows.RowFoldE
