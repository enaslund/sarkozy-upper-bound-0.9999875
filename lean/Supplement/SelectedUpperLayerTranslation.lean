module

public import Sarkozy.PartV.PositiveRoot
public import Sarkozy.SpectralD.CxCut
public import Sarkozy.Spectral.GlueStarOp
public import Sarkozy.Cuts.PerronGate

/-! Translation-invariant upper bounds for nonnegative physical layer kernels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.Layer

open Finset Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.InfluenceGlue
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Cuts.SpecData V) {p : ℕ} [Fact p.Prime]

def Invariant (v : EuclideanSpace ℝ (D.cut.Half → ZMod p)) : Prop :=
  ∀ (c : ZMod p) (x : D.cut.Half → ZMod p), v.ofLp (fun i => x i + c) = v.ofLp x

theorem weight_shift (hne : (injLabellings (ZMod p) D.G).Nonempty)
    (c : ZMod p) (x : D.cut.Half → ZMod p) :
    (D.halfLaw hne).weight (fun i => x i+c) = (D.halfLaw hne).weight x :=
  PartV.graphLaw_weight_translate D.halfGraph (D.half_nonempty hne) c x

theorem star_centered (hne : (injLabellings (ZMod p) D.G).Nonempty)
    (v : EuclideanSpace ℝ (D.cut.Half → ZMod p)) (hinv : Invariant D v) (h0 : ⟪Spectral.cutOne D hne,v⟫_ℝ=0) :
    ⟪v,Spectral.starOp D hne v⟫_ℝ = 0 := by
  suffices h : ∀ k (g : ZMod p → ℝ), ⟪l2Map (D.halfLaw hne) (fun x => g (x k)),v⟫_ℝ=0 from
    Spectral.starOp_perp D hne v v h h
  intro k g
  rw [Spectral.inner_l2Map_left]
  let f := fun x : D.cut.Half → ZMod p => Real.sqrt ((D.halfLaw hne).weight x)*v.ofLp x
  have hf (c : ZMod p) (x : D.cut.Half → ZMod p) : f (fun i => x i+c) = f x := by
    simp only [f,weight_shift D hne c x,hinv c x]
  have hmass : ∑ x, f x = 0 := by
    rw [Spectral.cutOne,Spectral.inner_l2Map_left] at h0
    simpa only [mul_one,f] using h0
  have hshift (c : ZMod p) : ∑ x, f x*g (x k+c) = ∑ x, f x*g (x k) := by
    have h := (Cx.shiftEquiv (U:=D.cut.Half) c).symm.sum_comp (fun x => f x*g (x k))
    simpa only [show ∀ x, (Cx.shiftEquiv (U:=D.cut.Half) c).symm x = fun i => x i+c from fun _ => rfl, hf] using h
  have hsum : ∑ c : ZMod p, ∑ x, f x*g (x k+c) = 0 := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    have htranslate (x : D.cut.Half → ZMod p) : ∑ c, g (x k+c) = ∑ c, g c :=
      Fintype.sum_equiv (Equiv.addLeft (x k)) _ _ fun _ => rfl
    simp_rw [htranslate]
    rw [← sum_mul,hmass,zero_mul]
  simp only [hshift,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hsum
  have hs := (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  convert hs using 1
  apply sum_congr rfl
  intro x _
  dsimp only [f]
  ring

@[instance_reducible] private def translations (p : ℕ) : MulAction (Multiplicative (ZMod p)) (D.cut.Half → ZMod p) where
  smul c x i := x i + c.toAdd
  one_smul x := by funext i; exact add_zero _
  mul_smul c d x := by
    funext i
    change x i + (c.toAdd + d.toAdd) = x i + d.toAdd + c.toAdd
    abel

/-- The Perron bound on the full space follows by testing the invariant vectors. -/
theorem perron (hne : (injLabellings (ZMod p) D.G).Nonempty) {B : ℝ}
    (hIbound : ∀ v : EuclideanSpace ℝ (D.cut.Half → ZMod p), Invariant D v →
      ⟪v,Spectral.cutOp D hne v⟫_ℝ ≤ B*‖v‖^2) (v : EuclideanSpace ℝ (D.cut.Half → ZMod p)) :
    ⟪v,Spectral.cutOp D hne v⟫_ℝ ≤ B*‖v‖^2 := by
  let : MulAction (Multiplicative (ZMod p)) (D.cut.Half → ZMod p) := translations D p
  let μ := D.halfLaw hne
  let G := fun x y => Real.sqrt (μ.weight x) * (D.cutK x y / D.cutZ hne) * Real.sqrt (μ.weight y)
  have hq (u : EuclideanSpace ℝ (D.cut.Half → ZMod p)) : ⟪u,Spectral.cutOp D hne u⟫_ℝ = Cuts.quadF G u.ofLp :=
    Spectral.inner_kernelOp _ _ _ _
  have hs (u : EuclideanSpace ℝ (D.cut.Half → ZMod p)) : ‖u‖^2 = Cuts.sqn u.ofLp := EuclideanSpace.real_norm_sq_eq u
  rw [hq,hs]
  apply Cuts.perron_gate (Γ := Multiplicative (ZMod p)) G
  · intro x y
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (D.cutK_nonneg _ _) (D.cutZ_pos hne).le)) (Real.sqrt_nonneg _)
  · intro x y
    dsimp only [G]
    rw [D.cutK_symm x y]
    ring
  · intro c x y
    change Real.sqrt ((D.halfLaw hne).weight (fun i => x i+c.toAdd)) *
      (D.cutK (fun i => x i+c.toAdd) (fun i => y i+c.toAdd) / D.cutZ hne) *
      Real.sqrt ((D.halfLaw hne).weight (fun i => y i+c.toAdd)) = _
    rw [weight_shift D hne c.toAdd x,weight_shift D hne c.toAdd y,Cx.cutK_shift]
  · intro f hf
    let u : EuclideanSpace ℝ (D.cut.Half → ZMod p) := WithLp.toLp 2 f
    have hI : Invariant D u := fun c x => hf (Multiplicative.ofAdd c) x
    exact (hq u).ge.trans ((hIbound u hI).trans_eq (by rw [hs]))

/-- A constant-row error δ and invariant centered upper norm ε give the
usual Schur complement δ²/(1−ε) for the top eigenvalue. -/
theorem upper (hne : (injLabellings (ZMod p) D.G).Nonempty) {δ ε : ℝ} (hε : ε < 1)
    (mixed : ∀ v, ⟪v,Spectral.cutOne D hne⟫_ℝ = 0 →
      |⟪v,Spectral.cutOp D hne (Spectral.cutOne D hne)⟫_ℝ| ≤ δ*‖v‖)
    (centered : ∀ v, Invariant D v → ⟪Spectral.cutOne D hne,v⟫_ℝ = 0 →
      ⟪v,Spectral.cutOp D hne v⟫_ℝ ≤ ε*‖v‖^2)
    (v : EuclideanSpace ℝ (D.cut.Half → ZMod p)) :
    ⟪v,Spectral.cutOp D hne v⟫_ℝ ≤ (1+δ^2/(1-ε))*‖v‖^2 := by
  apply perron D hne _ v
  intro v hinv
  let e := Spectral.cutOne D hne
  let T := Spectral.cutOp D hne
  let a := ⟪e,v⟫_ℝ
  let u := v-a • e
  have he : ‖e‖ = 1 := Spectral.norm_cutOne D hne
  have hee : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
  have heu : ⟪e,u⟫_ℝ = 0 := by dsimp only [u]; rw [inner_sub_right,inner_smul_right,hee,mul_one]; exact sub_self _
  have hue : ⟪u,e⟫_ℝ = 0 := (real_inner_comm _ _).trans heu
  have hv : v = a • e + u := by dsimp only [u]; abel
  have huI : Invariant D u := by
    intro c x
    simp only [u,e,PiLp.sub_apply,PiLp.smul_apply,Spectral.cutOne,l2Map_ofLp,hinv c x,weight_shift D hne c x]
  have hsplit : ‖v‖^2 = a^2 + ‖u‖^2 := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜:=ℝ) (a • e) u
      (by rw [real_inner_smul_left,heu,mul_zero])
    rw [←hv,norm_smul,he,mul_one,Real.norm_eq_abs] at hpy
    nlinarith only [hpy,sq_abs a]
  have hq : ⟪v,T v⟫_ℝ = a^2 + 2*a*⟪u,T e⟫_ℝ + ⟪u,T u⟫_ℝ := by
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    have hmean : ⟪e,T e⟫_ℝ=1 := Spectral.cutOp_mean D hne
    have hs : ⟪e,T u⟫_ℝ=⟪u,T e⟫_ℝ := ((Spectral.cutOp_isSymmetric D hne e u).symm).trans (real_inner_comm _ _)
    rw [hmean,hs]
    ring
  have hm := mixed u hue
  have hc := centered u huI heu
  have hcross : a*⟪u,T e⟫_ℝ ≤ |a| * (δ*‖u‖) :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hm (abs_nonneg a)))
  change ⟪v,T v⟫_ℝ ≤ (1+δ^2/(1-ε))*‖v‖^2
  rw [hq,hsplit]
  have hgap : 0 < 1-ε := by linarith
  have hy : 2 * |a| *(δ*‖u‖) ≤ (1-ε)*‖u‖^2 + (δ^2/(1-ε))*a^2 := by
    have hs := sq_nonneg ((1-ε)*‖u‖ - δ * |a|)
    have hh : (δ * |a|)^2 = δ^2*a^2 := by rw [mul_pow,sq_abs]
    rw [show (1-ε)*‖u‖^2+(δ^2/(1-ε))*a^2 = ((1-ε)^2*‖u‖^2+δ^2*a^2)/(1-ε) by field_simp,le_div_iff₀ hgap]
    nlinarith only [hs,hh]
  change ⟪u,T u⟫_ℝ ≤ ε*‖u‖^2 at hc
  nlinarith only [hcross,hc,hy,mul_nonneg (div_nonneg (sq_nonneg δ) hgap.le) (sq_nonneg ‖u‖)]

end Sarkozy.RecordInduction.UpperPrime.Layer
