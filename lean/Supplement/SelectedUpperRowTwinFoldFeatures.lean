module

public import Supplement.SelectedUpperRowTwinMarginal
public import Sarkozy.JointRows.StarContractAllPrimes

/-! Each leaf support is normalized using its least expensive coordinate.
Orthogonality gives one contraction for all singleton and higher features. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Fold
open Finset Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.FiveType Sarkozy.FiveType.Blocks Matrix
open scoped Matrix BigOperators
variable {p : ℕ} [Fact p.Prime] {X : Type*} [Fintype X] [DecidableEq X]

theorem support_wOp (hp : p ≠ 2) (νp : X → FiniteLaw (ZMod p)) (S : Finset X)
    (i₁ : X) (hi₁ : i₁∈S) {κ : ℝ} (hκ : ∀ a, (νp i₁).weight a ≤ κ / p) (f : ZMod p → ℝ) :
    ip (blockLaw νp) (wOp νp S f) (wOp νp S f) ≤
      κ * (p : ℝ)⁻¹ * ip (FiniteLaw.uniform (ZMod p)) f f := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hκ0 : 0 ≤ κ := by
    have := ((νp i₁).nonneg 0).trans (hκ 0)
    rwa [le_div_iff₀ hp0, zero_mul] at this
  have hP := Star.prod_gamma_le S hi₁ (fun i => gamMat (νp i)) (fun i _ => gamMat_posSemidef _)
    (fun i _ t => gam_self_le_one _ _) hκ0 (gamMat_le_odd hp _ (hκ))
  have hq := hP.dotProduct_mulVec_nonneg f
  simp only [star_trivial] at hq
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    quad_eq] at hq
  simp only [of_apply, gamMat] at hq
  have hd : f ⬝ᵥ f = ∑ t, f t * f t := rfl
  rw [hd] at hq
  rw [wOp_gram]
  simp only [FiniteLaw.expect_uniform, ZMod.card, ip]
  rw [Finset.sum_div]
  have hs : ∑ t, (∑ t', f t * f t' * ∏ i ∈ S, gam (νp i) t t') / p / p =
      (∑ t, ∑ t', f t * (∏ i ∈ S, gam (νp i) t t') * f t') / p / p := by
    rw [← Finset.sum_div, ← Finset.sum_div]
    congr 2
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring
  rw [hs]
  rw [div_div, show κ * (p : ℝ)⁻¹ * ((∑ t, f t * f t) / p) = κ * (∑ t, f t * f t) / (p * p) by
    field_simp]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

noncomputable def synthesis (νp : X→FiniteLaw (ZMod p)) (K : X→ℝ) (L : Finset X→ℝ)
    (𝒮 : Finset (Finset X)) (u : X→ZMod p→ℝ) (w : Finset X→ZMod p→ℝ) (x : X→ZMod p) : ℝ :=
  (∑ i,(Real.sqrt (K i))⁻¹*uOp νp i (u i) x) +
    ∑ S∈𝒮,(Real.sqrt (L S)*(Real.sqrt p)⁻¹)⁻¹*wOp νp S (w S) x

theorem synthesis_norm_of_arms (_hp : p ≠ 2) (νp : X → FiniteLaw (ZMod p)) (K : X→ℝ) (L : Finset X→ℝ) (hK : ∀i,0<K i) (hL : ∀S,0<L S)
    (hdens : ∀ i a, (νp i).weight a ≤ K i / p) (𝒮 : Finset (Finset X))
    (h𝒮 : ∀ S ∈ 𝒮, 2 ≤ S.card)
    (arms : ∀S∈𝒮,∀ g : ZMod p→ℝ,ip (blockLaw νp) (wOp νp S g) (wOp νp S g)≤
      L S*(p:ℝ)⁻¹*ip (FiniteLaw.uniform (ZMod p)) g g) (u : X → ZMod p → ℝ) (w : Finset X → ZMod p → ℝ) :
    ip (blockLaw νp) (synthesis νp K L 𝒮 u w) (synthesis νp K L 𝒮 u w) ≤
      (∑ i, ip (FiniteLaw.uniform (ZMod p)) (u i) (u i)) +
        ∑ S ∈ 𝒮, ip (FiniteLaw.uniform (ZMod p)) (w S) (w S) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let c (S : Finset X) := (Real.sqrt (L S) * (Real.sqrt p)⁻¹)⁻¹
  set a : X → (X → ZMod p) → ℝ := fun i x => (Real.sqrt (K i))⁻¹ * uOp νp i (u i) x with ha
  set b : Finset X → (X → ZMod p) → ℝ := fun S x => c S * wOp νp S (w S) x with hb
  have hF : synthesis νp K L 𝒮 u w = fun x => (∑ i, a i x) + ∑ S ∈ 𝒮, b S x := rfl
  have haS : ∀ i, Star.ExactSupport νp {i} (a i) := fun i =>
    exactSupport_const_mul νp (uOp_exactSupport νp i (u i)) _
  have hbS : ∀ S, Star.ExactSupport νp S (b S) := fun S =>
    exactSupport_const_mul νp (wOp_exactSupport νp S (w S)) _
  have hne : ∀ i, ∀ S ∈ 𝒮, ({i} : Finset X) ≠ S := fun i S hS hiS => by
    have := h𝒮 S hS
    rw [← hiS, Finset.card_singleton] at this
    omega
  rw [hF, ip_add_add, ip_sum_sum, ip_sum_sum, ip_sum_sum, ip_sum_sum]
  have haa : ∑ i, ∑ j, ip (blockLaw νp) (a i) (a j) = ∑ i, ip (blockLaw νp) (a i) (a i) :=
    sum_sum_diag _ _ fun i _ j _ hij => Star.hoeffding_orthogonal νp
      (by rw [Ne, Finset.singleton_inj]; exact hij) (haS i) (haS j)
  have hab : ∑ i, ∑ S ∈ 𝒮, ip (blockLaw νp) (a i) (b S) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun S hS =>
      Star.hoeffding_orthogonal νp (hne i S hS) (haS i) (hbS S)
  have hba : ∑ S ∈ 𝒮, ∑ i, ip (blockLaw νp) (b S) (a i) = 0 :=
    Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ =>
      Star.hoeffding_orthogonal νp (Ne.symm (hne i S hS)) (hbS S) (haS i)
  have hbb : ∑ S ∈ 𝒮, ∑ T ∈ 𝒮, ip (blockLaw νp) (b S) (b T) =
      ∑ S ∈ 𝒮, ip (blockLaw νp) (b S) (b S) :=
    sum_sum_diag _ _ fun S _ T _ hST => Star.hoeffding_orthogonal νp hST (hbS S) (hbS T)
  rw [haa, hab, hba, hbb, add_zero, add_zero]
  have hka : ∀ i, ip (blockLaw νp) (a i) (a i) ≤ ip (FiniteLaw.uniform (ZMod p)) (u i) (u i) := by
    intro i
    have h1 := ip_uOp_self_le νp i (hdens i) (u i)
    have h2 : ip (blockLaw νp) (a i) (a i) =
        (K i)⁻¹ * ip (blockLaw νp) (uOp νp i (u i)) (uOp νp i (u i)) := by
      simp only [ha, ip]
      rw [← FiniteLaw.expect_const_mul]
      refine FiniteLaw.expect_congr _ fun x => ?_
      have hk : (Real.sqrt (K i))⁻¹ * (Real.sqrt (K i))⁻¹ = (K i)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (hK i).le]
      linear_combination (uOp νp i (u i) x * uOp νp i (u i) x) * hk
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hK i).le)
    rwa [← mul_assoc, inv_mul_cancel₀ (hK i).ne', one_mul] at h3
  have hkb : ∀ S ∈ 𝒮, ip (blockLaw νp) (b S) (b S) ≤
      ip (FiniteLaw.uniform (ZMod p)) (w S) (w S) := by
    intro S hS
    have h1 := arms S hS (w S)
    have h2 : ip (blockLaw νp) (b S) (b S) = c S * c S * ip (blockLaw νp) (wOp νp S (w S))
        (wOp νp S (w S)) := by
      simp only [hb, ip]
      rw [← FiniteLaw.expect_const_mul]
      exact FiniteLaw.expect_congr _ fun x => by ring
    have hcc : c S * c S * ((L S) * (p : ℝ)⁻¹) = 1 := by
      dsimp only [c]
      rw [←mul_inv,mul_inv]
      have hsp0 : Real.sqrt p ≠ 0 := by positivity
      have hsL0 : Real.sqrt (L S) ≠ 0 := (Real.sqrt_pos.mpr (hL S)).ne'
      field_simp
      rw [Real.sq_sqrt hp0.le, Real.sq_sqrt (hL S).le]
      ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_self_nonneg (c S))
    calc c S * c S * ip (blockLaw νp) (wOp νp S (w S)) (wOp νp S (w S))
        ≤ c S * c S * ((L S) * (p : ℝ)⁻¹ * ip (FiniteLaw.uniform (ZMod p)) (w S) (w S)) := h3
      _ = ip (FiniteLaw.uniform (ZMod p)) (w S) (w S) := by
        rw [← mul_assoc, hcc, one_mul]
  exact add_le_add (Finset.sum_le_sum fun i _ => hka i) (Finset.sum_le_sum hkb)

theorem synthesis_norm (hp : p ≠ 2) (νp : X → FiniteLaw (ZMod p)) (K : X→ℝ) (L : Finset X→ℝ) (hK : ∀i,0<K i) (hL : ∀S,0<L S)
    (hdens : ∀ i a, (νp i).weight a ≤ K i / p) (𝒮 : Finset (Finset X))
    (h𝒮 : ∀ S ∈ 𝒮, 2 ≤ S.card)
    (pick : ∀S∈𝒮,∃ i∈S,∀a,(νp i).weight a≤L S/p) (u : X → ZMod p → ℝ) (w : Finset X → ZMod p → ℝ) :
    ip (blockLaw νp) (synthesis νp K L 𝒮 u w) (synthesis νp K L 𝒮 u w) ≤
      (∑ i, ip (FiniteLaw.uniform (ZMod p)) (u i) (u i)) +
        ∑ S ∈ 𝒮, ip (FiniteLaw.uniform (ZMod p)) (w S) (w S) := by
  apply synthesis_norm_of_arms hp νp K L hK hL hdens 𝒮 h𝒮 _ u w
  intro S hS g
  obtain ⟨i,hi,cap⟩ := pick S hS
  exact support_wOp hp νp S i hi cap g

/-- **`‖𝓕_X^* f‖ ≤ ‖f‖`** for `f ∈ L²_0(ν_X)`: the feature vector of `pure_block_identity`
has norm at most `‖f‖`. This is `hV` of `lem:joint-rows`(a) for one row. -/
theorem features_of_arms (hp : p ≠ 2) (νp : X → FiniteLaw (ZMod p)) (K : X→ℝ) (L : Finset X→ℝ) (hK : ∀i,0<K i) (hL : ∀S,0<L S)
    (hdens : ∀ i a, (νp i).weight a ≤ K i / p) (𝒮 : Finset (Finset X))
    (h𝒮 : ∀ S ∈ 𝒮, 2 ≤ S.card)
    (arms : ∀S∈𝒮,∀ g : ZMod p→ℝ,ip (blockLaw νp) (wOp νp S g) (wOp νp S g)≤
      L S*(p:ℝ)⁻¹*ip (FiniteLaw.uniform (ZMod p)) g g) {f : (X → ZMod p) → ℝ} (hf : (blockLaw νp).expect f = 0) :
    (∑ i, ip (FiniteLaw.uniform (ZMod p)) (featU νp (K i) f i) (featU νp (K i) f i)) +
        ∑ S ∈ 𝒮, ip (FiniteLaw.uniform (ZMod p)) (featW νp (L S) f S) (featW νp (L S) f S) ≤
      ip (blockLaw νp) f f := by
  set N : ℝ := (∑ i, ip (FiniteLaw.uniform (ZMod p)) (featU νp (K i) f i) (featU νp (K i) f i)) +
    ∑ S ∈ 𝒮, ip (FiniteLaw.uniform (ZMod p)) (featW νp (L S) f S) (featW νp (L S) f S) with hN
  set F := synthesis νp K L 𝒮 (fun i=>featU νp (K i) f i) (fun S=>featW νp (L S) f S) with hFdef
  -- the adjoint identity `⟨𝓕(𝓕^* f), f⟩ = ‖𝓕^* f‖²`
  have hadj : ip (blockLaw νp) F f = N := by
    have hU : ∀ i, ip (blockLaw νp) (fun x => (Real.sqrt (K i))⁻¹ * uOp νp i (featU νp (K i) f i) x) f =
        ip (FiniteLaw.uniform (ZMod p)) (featU νp (K i) f i) (featU νp (K i) f i) := by
      intro i
      have h1 := ip_uOp_adj νp i (featU νp (K i) f i) hf
      unfold ip at h1 ⊢
      rw [show (fun x => (Real.sqrt (K i))⁻¹ * uOp νp i (featU νp (K i) f i) x * f x) =
          fun x => (Real.sqrt (K i))⁻¹ * (uOp νp i (featU νp (K i) f i) x * f x) from
          funext fun x => by ring, FiniteLaw.expect_const_mul, h1, ← FiniteLaw.expect_const_mul]
      exact FiniteLaw.expect_congr _ fun a => by unfold featU; ring
    have hW : ∀ S, ip (blockLaw νp) (fun x => (Real.sqrt (L S) * (Real.sqrt p)⁻¹)⁻¹ *
        wOp νp S (featW νp (L S) f S) x) f =
        ip (FiniteLaw.uniform (ZMod p)) (featW νp (L S) f S) (featW νp (L S) f S) := by
      intro S
      have h1 := ip_wOp νp S (featW νp (L S) f S) f
      set c : ℝ := (Real.sqrt (L S) * (Real.sqrt p)⁻¹)⁻¹ with hc
      have hcen : featW νp (L S) f S =
          cen (FiniteLaw.uniform (ZMod p)) (fun t => c * wStar νp S f t) := by
        funext t; unfold featW cen; rw [FiniteLaw.expect_const_mul, hc]; ring
      have hmean : (FiniteLaw.uniform (ZMod p)).expect (featW νp (L S) f S) = 0 := by
        rw [hcen]; unfold cen
        rw [FiniteLaw.expect_sub, FiniteLaw.expect_const, sub_self]
      unfold ip at h1 ⊢
      rw [show (fun x => c * wOp νp S (featW νp (L S) f S) x * f x) =
          fun x => c * (wOp νp S (featW νp (L S) f S) x * f x) from funext fun x => by ring,
        FiniteLaw.expect_const_mul, h1, ← FiniteLaw.expect_const_mul]
      -- `c ⟨w, W^* f⟩ = ⟨w, w⟩` for `w = cen (c W^* f)`, which has mean zero
      have hw : ∀ t, c * wStar νp S f t = featW νp (L S) f S t +
          (FiniteLaw.uniform (ZMod p)).expect (fun t => c * wStar νp S f t) := by
        intro t; rw [hcen]; unfold cen; ring
      calc (FiniteLaw.uniform (ZMod p)).expect (fun ω => c * (featW νp (L S) f S ω * wStar νp S f ω))
          = (FiniteLaw.uniform (ZMod p)).expect (fun ω => featW νp (L S) f S ω * featW νp (L S) f S ω +
              (FiniteLaw.uniform (ZMod p)).expect (fun t => c * wStar νp S f t) *
                featW νp (L S) f S ω) :=
            FiniteLaw.expect_congr _ fun ω => by
              rw [show c * (featW νp (L S) f S ω * wStar νp S f ω) =
                featW νp (L S) f S ω * (c * wStar νp S f ω) by ring, hw ω]
              ring
        _ = _ := by rw [FiniteLaw.expect_add, FiniteLaw.expect_const_mul, hmean, mul_zero, add_zero]
    rw [hFdef]
    unfold synthesis
    have hsplit := ip_add_add (blockLaw νp)
    unfold ip at hU hW ⊢
    rw [show (fun x => ((∑ i, (Real.sqrt (K i))⁻¹ * uOp νp i (featU νp (K i) f i) x) +
        ∑ S ∈ 𝒮, (Real.sqrt (L S) * (Real.sqrt p)⁻¹)⁻¹ * wOp νp S (featW νp (L S) f S) x) * f x) =
        fun x => (∑ i, (Real.sqrt (K i))⁻¹ * uOp νp i (featU νp (K i) f i) x * f x) +
          ∑ S ∈ 𝒮, (Real.sqrt (L S) * (Real.sqrt p)⁻¹)⁻¹ * wOp νp S (featW νp (L S) f S) x * f x from
        funext fun x => by rw [add_mul, Finset.sum_mul, Finset.sum_mul],
      FiniteLaw.expect_add, expect_finset_sum, expect_finset_sum]
    simp only [hU, hW, hN, ip]
  -- Cauchy–Schwarz and the contraction
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact add_nonneg (Finset.sum_nonneg fun i _ => FiniteLaw.expect_nonneg _ fun _ =>
      mul_self_nonneg _) (Finset.sum_nonneg fun S _ => FiniteLaw.expect_nonneg _ fun _ =>
      mul_self_nonneg _)
  have hC := synthesis_norm_of_arms hp νp K L hK hL hdens 𝒮 h𝒮 arms (fun i=>featU νp (K i) f i) (fun S=>featW νp (L S) f S)
  rw [← hFdef, ← hN] at hC
  have hcs := FiniteLaw.cauchy_schwarz_sq (blockLaw νp) F f
  have hsq : ∀ g : (X → ZMod p) → ℝ, (blockLaw νp).expect (fun x => g x ^ 2) =
      ip (blockLaw νp) g g := fun g => FiniteLaw.expect_congr _ fun x => sq (g x)
  rw [hsq, hsq] at hcs
  unfold ip at hadj
  rw [hadj] at hcs
  have hff : 0 ≤ ip (blockLaw νp) f f := FiniteLaw.expect_nonneg _ fun _ => mul_self_nonneg _
  -- `N² ≤ ‖F‖² ‖f‖² ≤ N ‖f‖²`
  have h2 : N ^ 2 ≤ N * ip (blockLaw νp) f f := hcs.trans (mul_le_mul_of_nonneg_right hC hff)
  by_cases hN' : N = 0
  · rw [hN']; exact hff
  · have hNpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hN')
    nlinarith

theorem features (hp : p ≠ 2) (νp : X → FiniteLaw (ZMod p)) (K : X→ℝ) (L : Finset X→ℝ) (hK : ∀i,0<K i) (hL : ∀S,0<L S)
    (hdens : ∀ i a, (νp i).weight a ≤ K i / p) (𝒮 : Finset (Finset X))
    (h𝒮 : ∀ S ∈ 𝒮, 2 ≤ S.card)
    (pick : ∀S∈𝒮,∃ i∈S,∀a,(νp i).weight a≤L S/p) {f : (X → ZMod p) → ℝ} (hf : (blockLaw νp).expect f = 0) :
    (∑ i, ip (FiniteLaw.uniform (ZMod p)) (featU νp (K i) f i) (featU νp (K i) f i)) +
        ∑ S ∈ 𝒮, ip (FiniteLaw.uniform (ZMod p)) (featW νp (L S) f S) (featW νp (L S) f S) ≤
      ip (blockLaw νp) f f := by
  apply features_of_arms hp νp K L hK hL hdens 𝒮 h𝒮 _ hf
  intro S hS g
  obtain ⟨i,hi,cap⟩ := pick S hS
  exact support_wOp hp νp S i hi cap g

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Fold
