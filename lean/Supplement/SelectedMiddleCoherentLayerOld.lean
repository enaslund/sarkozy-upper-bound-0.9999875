module

public import Supplement.SelectedMiddleCoherentLayerPhysical
public import Supplement.SelectedMiddleL21Normalization
public import Sarkozy.PositiveRoots.Layer

/-! The untilted term of the coherent L21 expansion, in its actual fixed half chart.
The 515/p nonstar estimate, 240/p collision estimate and 12/p star constant give a
767/p bilinear error after removal of the rank-one term and the centered old stars. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer

open Sarkozy.Labellings Sarkozy.Cuts Sarkozy.InfluenceGlue Sarkozy.Recentering Sarkozy.SpectralD
open Sarkozy.BlockAdapter Sarkozy.BlockInputs Sarkozy.PartV
open scoped InnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)

noncomputable def oldKernel (x y : L21.cut.cut.Half→ZMod p) :=
  (2:ℝ)^L21.cut.crossPairs.card*L21.cut.cutK x y

noncomputable def oldStars := kernelForm (L21.cut.halfLaw hn) (L21.cut.halfLaw hn)
    (Spectral.starKer (p:=p) L21.cut)

noncomputable def starMass := oldStars hn (fun _ => 1) (fun _ => 1)

noncomputable def rank := kernelForm (L21.cut.halfLaw hn) (L21.cut.halfLaw hn) (fun _ _ => 1)

noncomputable def centeredOld := oldStars hn - starMass hn • rank hn

private theorem rank_apply (f g) : rank hn f g=(L21.cut.halfLaw hn).expect f*(L21.cut.halfLaw hn).expect g :=
  PositiveRoots.Layer.kernelForm_const_one _ _ _

private theorem old_one (hp : 2^24≤p) (w : WeilBound (ZMod p)) :
    |starMass hn|≤12/(p:ℝ) ∧ ∀ f, centeredOld hn f (fun _ => 1)=0 := by
  let μ := L21.cut.halfLaw hn
  let one : (L21.cut.cut.Half→ZMod p)→ℝ := fun _ => 1
  obtain ⟨a,small,eigen⟩ := L21.constant_stars (by omega : p≠2) w hn
  have act (f) : oldStars hn f one=(2*a)*μ.expect f := by
    change kernelForm μ μ (Spectral.starKer L21.cut) f one=_
    rw [←Spectral.inner_l2Map_kernelOp]
    change ⟪l2Map μ f,Spectral.starOp L21.cut hn (Spectral.cutOne L21.cut hn)⟫_ℝ=_
    rw [eigen,inner_smul_right]
    change _*⟪l2Map μ f,l2Map μ one⟫_ℝ=_
    simp only [inner_l2Map,one,mul_one]
  have m : starMass hn=2*a := by
    change oldStars hn one one=2*a
    rw [act, show μ.expect one = 1 from μ.expect_const 1,mul_one]
  constructor
  · rw [m,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    simp only [div_eq_mul_inv] at small ⊢
    linarith only [small]
  · intro f
    change oldStars hn f one-starMass hn*rank hn f one=0
    rw [rank_apply,act,m]
    simp only [one,FiniteLaw.expect_const,mul_one,μ,sub_self]

private theorem map_norm {X : Type*} [Fintype X] (μ : FiniteLaw X) (f) : ‖l2Map μ f‖=nrm μ f := by
  have e := norm_l2Map_sq μ f
  rw [←nrm_sq_expect] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp e

theorem untilted_error (hp : 2^24≤p) (w : WeilBound (ZMod p)) (f g) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ oldKernel f g-μ.expect f*μ.expect g-centeredOld hn f g|≤
      (767/(p:ℝ))*nrm μ f*nrm μ g := by
  dsimp only
  let μ := L21.cut.halfLaw hn
  let x := l2Map μ f
  let y := l2Map μ g
  let u := Spectral.cutOne L21.cut hn
  have xy : kernelForm μ μ oldKernel f g=⟪x,Cx.K0op L21.cut hn y⟫_ℝ :=
    (Spectral.inner_l2Map_kernelOp μ oldKernel f g).symm
  have star : oldStars hn f g=⟪x,Spectral.starOp L21.cut hn y⟫_ℝ :=
    (Spectral.inner_l2Map_kernelOp μ _ f g).symm
  have left : ⟪x,u⟫_ℝ=μ.expect f := by
    change ⟪l2Map μ f,l2Map μ (fun _ => 1)⟫_ℝ=_
    simp only [inner_l2Map,mul_one]
  have right : ⟪u,y⟫_ℝ=μ.expect g := by
    change ⟪l2Map μ (fun _ => 1),l2Map μ g⟫_ℝ=_
    simp only [inner_l2Map,one_mul]
  have bound (op : _ →ₗ[ℝ] _) (b : ℝ) (h : ‖op y‖≤b*‖y‖) :
      |⟪x,op y⟫_ℝ|≤b*nrm μ f*nrm μ g := by
    calc
      _ ≤ ‖x‖*‖op y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖*(b*‖y‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by dsimp only [x,y]; rw [map_norm,map_norm]; ring
  have N := bound _ _ (L21.nonstar_op hp w hn y)
  have K := bound _ _ (L21.physical_collision hp w hn y)
  have m := (old_one hn hp w).1
  have e : |starMass hn*(μ.expect f*μ.expect g)| ≤ (12/(p:ℝ))*nrm μ f*nrm μ g := by
    simp only [abs_mul]
    calc
      _ ≤ (12/(p:ℝ))*(nrm μ f*nrm μ g) := mul_le_mul m (mul_le_mul (abs_expect_le_nrm μ f)
        (abs_expect_le_nrm μ g) (abs_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = _ := by ring
  change |kernelForm μ μ oldKernel f g-μ.expect f*μ.expect g-
    (oldStars hn f g-starMass hn*rank hn f g)|≤_
  rw [xy,Cx.K0_expansion _ _ (by omega),inner_sub_right,inner_add_right,inner_add_right,inner_smul_right,
    show Spectral.cutOne L21.cut hn=u from rfl,left,right,star,rank_apply]
  rw [abs_le] at N K e ⊢
  dsimp only [μ] at *
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith only [N.1,N.2,K.1,K.2,e.1,e.2]

theorem centeredOld_kills_constants (hp : 2^24≤p) (w : WeilBound (ZMod p)) (f) :
    centeredOld hn f (fun _ => 1)=0 := (old_one hn hp w).2 f

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
