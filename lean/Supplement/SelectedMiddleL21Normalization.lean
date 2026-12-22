module

public import Supplement.SelectedMiddleL21Nonstar
public import Supplement.SelectedMiddleL21Collision
public import Supplement.SelectedMiddleL21Stars
public import Sarkozy.Spectral.Centring

/-! On the physical L21 half law, all column stars have constant field
mean. Only nonstars and collisions can couple the cut's constant vector
to its orthogonal complement. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L21
open Finset Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.InfluenceGlue
open scoped InnerProductSpace

variable {p : ℕ} [Fact p.Prime]

theorem nonstar_op (hp : 2^24 ≤ p) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) (u : EuclideanSpace ℝ (Half → ZMod p)) :
    ‖Cx.nsOp cut hne u‖ ≤ (515/(p:ℝ))*‖u‖ :=
  Cx.kernelOp_norm_le_of_bilinear (cut.halfLaw hne) _ (by positivity)
    (physical_nonstar hp w (cut.half_nonempty hne)) u

theorem constant_stars (hp : p≠2) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) :
    ∃ a : ℝ, |a| ≤ 6/(p:ℝ) ∧ Spectral.starOp cut hne (Spectral.cutOne cut hne) =
      (2*a) • Spectral.cutOne cut hne := by
  let μ := cut.halfLaw hne
  let c := Spectral.starCoef (p:=p) cut
  let a := Spectral.starConst (F:=ZMod p) cut.Nset c
  have hEmpty : ∀ k : Half, (cut.Nset k).powerset.filter (fun J => 3 ≤ J.card) = ∅ := by decide +kernel
  have hw : Spectral.Wst (F:=ZMod p) cut.Nset = 0 := by simp only [Spectral.Wst,hEmpty,sum_empty,sum_const_zero,mul_zero]
  have hcard : (∑ k : Half,(cut.Nset k).card.choose 2) = 6 := by decide +kernel
  have hs : Spectral.Pst (F:=ZMod p) cut.Nset = 6/(p:ℝ) := by
    rw [Spectral.Pst_eq_binom,← Nat.cast_sum,hcard,ZMod.card]; push_cast; ring
  have ha := Spectral.abs_starConst_le (F:=ZMod p) cut.Nset c (Spectral.starCoef_abs_le cut)
  rw [hs] at ha
  refine ⟨a,ha,?_⟩
  have hfun (x : Half → ZMod p) (hx : μ.weight x ≠ 0) : Spectral.starFunction cut.Nset c x = a := by
    have h := Spectral.star_function_bounds (by rwa [ZMod.ringChar_zmod_n]) w cut.Nset c (Spectral.starCoef_abs_le cut)
      x (Spectral.injective_of_halfLaw_ne_zero cut hne hx)
    rwa [hw,abs_nonpos_iff,sub_eq_zero] at h
  have hmap : l2Map μ (Spectral.starFunction cut.Nset c) = a • Spectral.cutOne cut hne := by
    ext x
    by_cases hx : μ.weight x = 0
    · change √(μ.weight x)*_ = a*(√(μ.weight x)*1)
      rw [hx,Real.sqrt_zero]; ring
    · change √(μ.weight x)*Spectral.starFunction cut.Nset c x = a*(√(μ.weight x)*1)
      rw [hfun x hx]; ring
  have hone : ⟪Spectral.cutOne cut hne,Spectral.cutOne cut hne⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,Spectral.norm_cutOne]; norm_num
  rw [Spectral.stars_c cut hp hne,hmap,inner_smul_right,hone,mul_one,← add_smul]
  congr 1
  ring

theorem normalization (hp : 2^24 ≤ p) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) :
    1-767/(p:ℝ) ≤ Cx.Z0 cut hne := by
  let e := Spectral.cutOne cut hne
  obtain ⟨a,ha,hst⟩ := constant_stars (by omega : p≠2) w hne
  have hi : ⟪e,Spectral.starOp cut hne e⟫_ℝ = 2*a := by
    dsimp only [e]; rw [hst,inner_smul_right,real_inner_self_eq_norm_sq,Spectral.norm_cutOne]; ring
  have hz : 2*|a| ≤ 12/(p:ℝ) := by calc
    _ ≤ 2*(6/(p:ℝ)) := by linarith only [ha]
    _ = _ := by ring
  have h := (Spectral.mucentre_Z (𝕜:=ℝ) (Cx.K0op cut hne) (Spectral.starOp cut hne) (Cx.nsOp cut hne)
    (Cx.collOp cut hne) e (Spectral.norm_cutOne cut hne) (Cx.K0_expansion cut hne (by omega)) hi hz
    (nonstar_op hp w hne) (physical_collision hp w hne)).2
  dsimp only [e] at h
  rw [Cx.inner_K0_one,Real.norm_eq_abs,abs_le] at h
  rw [show 12/(p:ℝ)+515/p+240/p=767/p by ring] at h
  linarith only [h.1]

theorem coupling (hp : 2^24 ≤ p) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) :
    ‖Spectral.cutOp cut hne (Spectral.cutOne cut hne)-Spectral.cutOne cut hne‖ ≤ 760/(p:ℝ) := by
  let e := Spectral.cutOne cut hne
  obtain ⟨a,_,hst⟩ := constant_stars (by omega : p≠2) w hne
  have hp' : (16777216:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith only [hp']
  have hsmall : 767/(p:ℝ) < 1 := (div_lt_one hpos).mpr (by linarith only [hp'])
  have hst0 : ‖Spectral.starOp cut hne e - ⟪e,Spectral.starOp cut hne e⟫_ℝ • e‖ ≤ 0 := by
    dsimp only [e]
    rw [hst,inner_smul_right,real_inner_self_eq_norm_sq,Spectral.norm_cutOne]
    simp
  let E := EuclideanSpace ℝ (Half → ZMod p)
  have hperp (h h' : E) (_ : ⟪e,h⟫_ℝ=0) (hh : ∀ v ∈ (⊤:Submodule ℝ E),⟪v,h⟫_ℝ=0)
      (_ : ⟪e,h'⟫_ℝ=0) (_ : ∀ v ∈ (⊤:Submodule ℝ E),⟪v,h'⟫_ℝ=0) : ⟪h',Spectral.starOp cut hne h⟫_ℝ=0 := by
    have hz : h=0 := inner_self_eq_zero.mp (hh h (Submodule.mem_top))
    simp only [hz,map_zero,inner_zero_right]
  have h := (Spectral.mucentre_inputs (Spectral.cutOp cut hne) (Cx.K0op cut hne) (Spectral.starOp cut hne)
    (Cx.nsOp cut hne) (Cx.collOp cut hne) e (Spectral.norm_cutOne cut hne) ⊤ hsmall (normalization hp w hne)
    (Cx.cutOp_eq_K0 cut hne) (Cx.K0_expansion cut hne (by omega)) (Spectral.cutOp_mean cut hne) hperp hst0
    (nonstar_op hp w hne) (physical_collision hp w hne)).1
  refine h.trans ?_
  rw [div_le_iff₀ (sub_pos.mpr hsmall)]
  field_simp
  nlinarith only [hp']

end Sarkozy.RecordInduction.MiddleRoot.L21
