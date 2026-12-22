module

public import Supplement.PhysicalUpperLENeumann

/-! The centered invariant subspaces for the Neumann construction are
fixed by the actual pair law and the old marginal. The two conditional
operators preserve them, including when either raw marginal has zeros. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.LE
open Finset Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.UpperComparison Sarkozy.Structured

variable {X : Type*} [Fintype X]

/-- Simultaneous relabelings preserving the raw pair and both old marginals. -/
structure PairSymmetry (ν : FiniteLaw (X × X)) (m : FiniteLaw X) where
  left : X ≃ X
  right : X ≃ X
  pair : ∀ x z, ν.weight (left x,right z) = ν.weight (x,z)
  old_left : ∀ x, m.weight (left x) = m.weight x
  old_right : ∀ z, m.weight (right z) = m.weight z

variable {ν : FiniteLaw (X × X)} {m : FiniteLaw X}

noncomputable def PairSymmetry.onLeft (s : PairSymmetry ν m) : SX ν ≃ SX ν :=
  s.left.subtypeEquiv fun x => by rw [OneWayData.mX_inv s.left s.right s.pair x]

noncomputable def PairSymmetry.onRight (s : PairSymmetry ν m) : SY ν ≃ SY ν :=
  s.right.subtypeEquiv fun z => by rw [OneWayData.mY_inv s.left s.right s.pair z]

/-- The functions with zero mean fixed by the indicated permutations. -/
noncomputable def centeredInvariant {A G : Type*} [Fintype A] (P : FiniteLaw A) (σ : G → A ≃ A) :
    Submodule ℝ (A → ℝ) where
  carrier := {f | P.expect f = 0 ∧ ∀ s x, f (σ s x) = f x}
  zero_mem' := ⟨P.expect_const 0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,hfs⟩ ⟨hg,hgs⟩
    exact ⟨(P.expect_add f g).trans (by rw [hf,hg,add_zero]),fun s x => by simp [hfs,hgs]⟩
  smul_mem' := by
    rintro c f ⟨hf,hfs⟩
    exact ⟨(P.expect_const_mul c f).trans (by rw [hf,mul_zero]),fun s x => by simp [hfs]⟩

noncomputable abbrev leftSpace (ν : FiniteLaw (X × X)) (m : FiniteLaw X) :=
  centeredInvariant (resX ν) (PairSymmetry.onLeft (ν:=ν) (m:=m))

noncomputable abbrev rightSpace (ν : FiniteLaw (X × X)) (m : FiniteLaw X) :=
  centeredInvariant (resY ν) (PairSymmetry.onRight (ν:=ν) (m:=m))

theorem condA_invariantSpace (g : SY ν → ℝ) (hg : g ∈ rightSpace ν m) : condA ν g ∈ leftSpace ν m := by
  obtain ⟨hg₀,hgs⟩ := hg
  constructor
  · have he := resP_condA ν (fun _ => 1) g
    simpa only [ip,one_mul,resP_snd,hg₀] using he.symm
  · intro s x
    change (∑ z : SY ν, ν.weight (s.left x.1,z.1)*g z) / mX ν (s.left x.1) = _
    rw [OneWayData.mX_inv s.left s.right s.pair,← s.onRight.sum_comp (fun z : SY ν => ν.weight (s.left x.1,z.1)*g z)]
    change (∑ z : SY ν, ν.weight (s.left x.1,s.right z.1)*g (s.onRight z)) / _ = _
    simp only [s.pair,hgs]; rfl

theorem condB_invariantSpace (f : SX ν → ℝ) (hf : f ∈ leftSpace ν m) : condB ν f ∈ rightSpace ν m := by
  obtain ⟨hf₀,hfs⟩ := hf
  constructor
  · have he := resP_condB ν f (fun _ => 1)
    simpa only [ip,mul_one,resP_fst,hf₀] using he.symm
  · intro s z
    change (∑ x : SX ν, ν.weight (x.1,s.right z.1)*f x) / mY ν (s.right z.1) = _
    rw [OneWayData.mY_inv s.left s.right s.pair,← s.onLeft.sum_comp (fun x : SX ν => ν.weight (x.1,s.right z.1)*f x)]
    change (∑ x : SX ν, ν.weight (s.left x.1,s.right z.1)*f (s.onLeft x)) / _ = _
    simp only [s.pair,hfs]; rfl

theorem tu_invariantSpace {U : ℝ} (hd : ∀ x, |m.weight x - mX ν x| ≤ U * mX ν x) : tu ν m ∈ leftSpace ν m := by
  constructor
  · have hs : ∑ x : SX ν, (m.weight x.1 - mX ν x.1) = 0 := by
      rw [sum_SX ν (fun x => m.weight x - mX ν x) (fun x hx => by
        have h := hd x; rw [hx,mul_zero,abs_nonpos_iff] at h; simpa only [hx] using h),sum_sub_distrib,m.total,sum_mX,sub_self]
    refine (sum_congr rfl fun (x : SX ν) _ => ?_).trans hs
    change mX ν x.1 * (m.weight x.1 / mX ν x.1 - 1) = _
    field_simp [x.2]
  · intro s x
    change m.weight (s.left x.1) / mX ν (s.left x.1) - 1 = _
    rw [s.old_left, OneWayData.mX_inv s.left s.right s.pair]; rfl

theorem tv_invariantSpace {U : ℝ} (hd : ∀ z, |m.weight z - mY ν z| ≤ U * mY ν z) : tv ν m ∈ rightSpace ν m := by
  constructor
  · have hs : ∑ z : SY ν, (m.weight z.1 - mY ν z.1) = 0 := by
      rw [sum_SY ν (fun z => m.weight z - mY ν z) (fun z hz => by
        have h := hd z; rw [hz,mul_zero,abs_nonpos_iff] at h; simpa only [hz] using h),sum_sub_distrib,m.total,sum_mY,sub_self]
    refine (sum_congr rfl fun (z : SY ν) _ => ?_).trans hs
    change mY ν z.1 * (m.weight z.1 / mY ν z.1 - 1) = _
    field_simp [z.2]
  · intro s z
    change m.weight (s.right z.1) / mY ν (s.right z.1) - 1 = _
    rw [s.old_right, OneWayData.mY_inv s.left s.right s.pair]; rfl

theorem conditional_sup {V : Type*} [Fintype V] (w : V → ℝ) (P : FiniteLaw V) (g : V → ℝ)
    {M K : ℝ} (hM : 0 < M) (hK : 0 ≤ K) (hm : ∀ z, 0 < P.weight z)
    (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = M) (hb : ∀ z, w z ≤ K^2*M*P.weight z) :
    |(∑ z, w z*g z)/M| ≤ K*nrm P g := by
  have h := cs_weighted w P.weight g hm hw hb hs
  rw [show K^2*M*M=(K*M)^2 by ring,Real.sqrt_sq (mul_nonneg hK hM.le)] at h
  rw [abs_div,abs_of_pos hM,div_le_iff₀ hM]
  change _ ≤ K * Real.sqrt (∑ z, P.weight z * (g z*g z)) * M
  linarith

/-- A bound for either residual obtained from the restricted correlation
and the larger of the two old-density deficits in the raw marginal norms. -/
noncomputable def residualCap (ν : FiniteLaw (X × X)) (m : FiniteLaw X) (ρ : ℝ) : ℝ :=
  (1 + ρ) * max (nrm (resX ν) (tu ν m)) (nrm (resY ν) (tv ν m))

theorem sub_norm_le {A : Type*} [Fintype A] (P : FiniteLaw A) (f g : A → ℝ) :
    nrm P (f - g) ≤ nrm P f + nrm P g := by
  change nrm P (fun x => f x - g x) ≤ _
  simpa only [sub_eq_add_neg,nrm_neg] using nrm_add_le P f (fun x => -g x)

/-- Estimates on the uncorrected pair only. Invariant spaces, their stability,
the membership of the targets and both conditional sup estimates are derived. -/
structure InvariantEstimates (ν : FiniteLaw (X × X)) (m : FiniteLaw X) where
  U : ℝ
  K : ℝ
  ρ : ℝ
  N : ℕ
  N_pos : 1 ≤ N
  K_nonneg : 0 ≤ K
  ρ_nonneg : 0 ≤ ρ
  ρ_lt : ρ < 1
  density_left : ∀ x, |m.weight x - mX ν x| ≤ U * mX ν x
  density_right : ∀ z, |m.weight z - mY ν z| ≤ U * mY ν z
  contract : ∀ g ∈ rightSpace ν m, nrm (resX ν) (condA ν g) ≤ ρ * nrm (resY ν) g
  density_sup : ∀ x z, ν.weight (x,z) ≤ K^2 * mX ν x * mY ν z
  gate : 2 * denseFN N U K ρ (residualCap ν m ρ) < 1

noncomputable def InvariantEstimates.toNeumann (D : InvariantEstimates ν m) : NeumannData ν m where
  left := leftSpace ν m
  right := rightSpace ν m
  left_centered := fun _ h => h.1
  right_centered := fun _ h => h.1
  map_left := condA_invariantSpace
  map_right := condB_invariantSpace
  target_left := tu_invariantSpace D.density_left
  target_right := tv_invariantSpace D.density_right
  U := D.U
  K := D.K
  ρ := D.ρ
  e := residualCap ν m D.ρ
  N := D.N
  N_pos := D.N_pos
  K_nonneg := D.K_nonneg
  ρ_nonneg := D.ρ_nonneg
  ρ_lt := D.ρ_lt
  density_left := D.density_left
  density_right := D.density_right
  contract := D.contract
  conditional_left g x := conditional_sup (fun z : SY ν => ν.weight (x.1,z.1)) (resY ν) g
    (resX_pos ν x) D.K_nonneg (resY_pos ν) (fun z => ν.nonneg _) (sum_SY_weight ν _) (fun z => D.density_sup _ _)
  conditional_right f z := conditional_sup (fun x : SX ν => ν.weight (x.1,z.1)) (resX ν) f
    (resY_pos ν z) D.K_nonneg (resX_pos ν) (fun x => ν.nonneg _) (sum_SX_weight ν _) (fun x => by
      change _ ≤ D.K^2 * mY ν z.1 * mX ν x.1
      rw [mul_right_comm]; exact D.density_sup _ _)
  residual_left := by
    let a := nrm (resX ν) (tu ν m)
    let b := nrm (resY ν) (tv ν m)
    have h := D.contract _ (tv_invariantSpace D.density_right)
    have h₁ := sub_norm_le (resX ν) (tu ν m) (condA ν (tv ν m))
    change _ ≤ (1 + D.ρ) * max a b
    linarith [le_max_left a b,mul_le_mul_of_nonneg_left (le_max_right a b) D.ρ_nonneg]
  residual_right := by
    let a := nrm (resX ν) (tu ν m)
    let b := nrm (resY ν) (tv ν m)
    have h := adjoint_nrm_le (resP ν) (resX ν) (resY ν) (condA ν) (condB ν)
      (resP_condA ν) (resP_condB ν) (leftSpace ν m) (rightSpace ν m) condB_invariantSpace
      D.ρ_nonneg D.contract _ (tu_invariantSpace D.density_left)
    have h₁ := sub_norm_le (resY ν) (tv ν m) (condB ν (tu ν m))
    change _ ≤ (1 + D.ρ) * max a b
    linarith [le_max_right a b,mul_le_mul_of_nonneg_left (le_max_left a b) D.ρ_nonneg]
  gate := D.gate

end Sarkozy.RecordInduction.UpperRepair.LE
