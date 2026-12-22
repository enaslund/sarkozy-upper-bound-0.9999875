module

public import Supplement.SelectedMiddleCoherentLayerExceptional

/-! Weighted deletion of actual cross-half collisions from the coherent tilt.
Ordinary scores multiply the physical 240/p collision bound. Above 15 the
three-coordinate matching count applies and absorbs the unrestricted score. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Finset Sarkozy.Labellings Sarkozy.BlockAdapter Sarkozy.PartV Sarkozy.BlockInputs
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD Sarkozy.InfluenceGlue
open scoped InnerProductSpace

section Domination
variable {X : Type*} [Fintype X]

theorem dominated_form (μ : FiniteLaw X) (K L : X→X→ℝ) (bound : ∀ x y,|K x y|≤L x y) (f g : X→ℝ) :
    |kernelForm μ μ K f g|≤kernelForm μ μ L (fun x=>|f x|) (fun x=>|g x|) := by
  rw [kernelForm_apply,kernelForm_apply]
  apply (μ.abs_expect_le _).trans
  apply μ.expect_mono;intro x
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (μ.abs_expect_le _).trans
  apply μ.expect_mono;intro y
  rw [abs_mul];exact mul_le_mul_of_nonneg_right (bound x y) (abs_nonneg _)

theorem norm_abs (μ : FiniteLaw X) (f : X→ℝ) : nrm μ (fun x=>|f x|)=nrm μ f := by
  apply (sq_eq_sq₀ (nrm_nonneg _ _) (nrm_nonneg _ _)).mp
  simp only [nrm_sq_expect,sq_abs]
end Domination

variable {p : ℕ} [Fact p.Prime]

private theorem coll_range (x y : L21.Half→ZMod p) : 0≤Cx.collKer L21.cut x y ∧ Cx.collKer L21.cut x y≤4096 := by
  classical
  unfold Cx.collKer
  split
  · norm_num
  · constructor
    · exact prod_nonneg (fun q _=>(Sarkozy.Extraction.coverRow_one_add_chi _).1)
    · unfold Cx.prodKer
      calc _ ≤ ∏ _∈L21.cut.crossPairs,(2:ℝ) :=
        prod_le_prod₀ (fun q _=>(Sarkozy.Extraction.coverRow_one_add_chi _).1) (fun q _=>(Sarkozy.Extraction.coverRow_one_add_chi _).2)
           _ = _ := by rw [prod_const,show L21.cut.crossPairs.card=12 by decide +kernel];norm_num

private theorem pointwise_weight (hp : 2^45≤p) (x y : L21.Half→ZMod p) :
    |Cx.collKer L21.cut x y*scoreChange x y|≤800*Cx.collKer L21.cut x y+(40*(p:ℝ)*4096)*exceptionalIndicator x y := by
  let Q := Cx.collKer L21.cut x y
  let s := traceScore x y
  have p1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have sr : Real.sqrt p≤(p:ℝ) := by nlinarith only [Real.sq_sqrt (Nat.cast_nonneg p),sq_nonneg (Real.sqrt p-1),p1]
  have z : |scoreChange x y|≤2*(67/40)*|s|+(67/40)^2*(s^2+13/75) := by
    unfold scoreChange
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num [tilt] : (0:ℝ)<tilt)]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by norm_num : (0:ℝ)≤13/75)];rfl)
  have cb := coll_range x y
  change 0≤Q ∧ Q≤4096 at cb
  rw [abs_mul,abs_of_nonneg cb.1]
  by_cases hs : 15 < |s|
  · have u : |s|≤(13/5)*Real.sqrt p := CoherentDictionary.dictionary39_unrestricted _
    have s2 := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at s2
    have bound : |scoreChange x y|≤40*(p:ℝ) := by linarith only [z,u,s2,sr,p1]
    have e : exceptionalIndicator x y=1 := by change (if 15 < |s| then (1:ℝ) else 0)=1;rw [ite_eq_left hs]
    rw [e,mul_one]
    change Q*|scoreChange x y|≤800*Q+_
    linarith only [mul_le_mul cb.2 bound (abs_nonneg _) (by norm_num : (0:ℝ)≤4096),cb.1]
  · have b : |s|≤15 := le_of_not_gt hs
    have h2 := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at h2
    have small : |scoreChange x y|≤800 := by linarith only [z,b,h2]
    have e : exceptionalIndicator x y=0 := by change (if 15 < |s| then (1:ℝ) else 0)=0;rw [ite_eq_right hs]
    rw [e,mul_zero,add_zero,mul_comm (800:ℝ)]
    exact mul_le_mul_of_nonneg_left small cb.1

variable (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)

theorem coll_form (hp : 2^45≤p) (w : WeilBound (ZMod p)) (f g : (L21.Half→ZMod p)→ℝ) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ (Cx.collKer L21.cut) f g|≤(240/(p:ℝ))*nrm μ f*nrm μ g := by
  intro μ
  let a := l2Map μ f
  let b := l2Map μ g
  have n (v : (L21.Half→ZMod p)→ℝ) : ‖l2Map μ v‖=nrm μ v := by
    have e := norm_l2Map_sq μ v
    rw [←nrm_sq_expect] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (nrm_nonneg _ _)).mp e
  have c := L21.physical_collision (by omega : 2^24≤p) w hn b
  rw [←Spectral.inner_l2Map_kernelOp]
  change |⟪a,Cx.collOp L21.cut hn b⟫_ℝ|≤_
  calc _ ≤ ‖a‖*‖Cx.collOp L21.cut hn b‖ := abs_real_inner_le_norm _ _
       _ ≤ ‖a‖*((240/(p:ℝ))*‖b‖) := mul_le_mul_of_nonneg_left c (norm_nonneg _)
       _ = _ := by dsimp only [a,b];rw [n,n];ring

theorem weighted_collision (hp : 2^45≤p) (w : WeilBound (ZMod p)) (f g : (L21.Half→ZMod p)→ℝ) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ (fun x y=>Cx.collKer L21.cut x y*scoreChange x y) f g|≤(200000/(p:ℝ))*nrm μ f*nrm μ g := by
  intro μ
  let F := fun x=>|f x|
  let G := fun x=>|g x|
  have bound := dominated_form μ _ _ (pointwise_weight hp) f g
  rw [PositiveRoots.Layer.kernelForm_add_kernel,PositiveRoots.kernelForm_smul,PositiveRoots.kernelForm_smul] at bound
  have a := (le_abs_self _).trans (coll_form hn hp w F G)
  have b := (le_abs_self _).trans (exceptional_form hp w hn F G)
  change _≤_*nrm μ F*nrm μ G at a b
  have nF : nrm μ F=nrm μ f := norm_abs _ _
  have nG : nrm μ G=nrm μ g := norm_abs _ _
  rw [nF,nG] at a b
  have pc : (2^45:ℝ)≤p := by exact_mod_cast hp
  have p0 : (0:ℝ)<p := by linarith only [pc]
  have extra : (40*(p:ℝ)*4096)*(144*262144/(p:ℝ)^3)≤8000/(p:ℝ) := by
    field_simp
    linarith only [pc]
  have ex := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right extra (nrm_nonneg μ f)) (nrm_nonneg μ g)
  exact bound.trans (((add_le_add (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤800)) (mul_le_mul_of_nonneg_left b (show 0≤40*(p:ℝ)*4096 by positivity))).trans
    (by calc _ = 800*(240/(p:ℝ))*nrm μ f*nrm μ g + ((40*(p:ℝ)*4096)*(144*262144/(p:ℝ)^3)*nrm μ f*nrm μ g) := by ring
             _ ≤ _ := (add_le_add (le_refl _) ex).trans_eq (by ring))))
end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
