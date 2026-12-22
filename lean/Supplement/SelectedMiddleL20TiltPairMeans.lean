module

public import Supplement.SelectedMiddleL20TiltRowGate

/-! Weighted core-pair moments. Square-affine invariance and interchange of
the two labels of the external score pair give the same conditional moment
for every external ordered pair. This also holds when the core is weighted
by the square of its rectangle row mass. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairMeans
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Protected.Features (aNorm)
variable {p : ℕ} [Fact p.Prime]

theorem aff_score {α : ZMod p} (β : ZMod p) (hα : quadraticChar (ZMod p) α=1) (a b : ZMod p×ZMod p) :
    pairScore (affPair α β a) (affPair α β b)=pairScore a b := by
  unfold pairScore
  congr 1
  let e := (Equiv.mulLeft₀ α (ne_zero_of_chi hα)).trans (Equiv.addRight β)
  rw [← Equiv.sum_comp e]
  exact sum_congr rfl fun z _ => by simp only [e,Equiv.trans_apply,Equiv.coe_addRight,Equiv.mulLeft₀_apply,
    affPair,psiP,chi_affine hα]

theorem row_const {X : Type*} [Fintype X] [Nonempty X] (h3 : p%4=3)
    (φ : X→ZMod p×ZMod p) (m : X→ℝ) (W : ℝ→ℝ)
    (action : ∀ (α _β : ZMod p), quadraticChar (ZMod p) α=1 → X≃X)
    (hφ : ∀ α β hα x, φ (action α β hα x)=affPair α β (φ x))
    (hm : ∀ α β hα x,m (action α β hα x)=m x) (a b : PairT (ZMod p)) :
    (FiniteLaw.uniform X).expect (fun x => m x*W (pairScore a.val (φ x))) =
      (FiniteLaw.uniform X).expect (fun x => m x*W (pairScore b.val (φ x))) := by
  let m' (v w : ZMod p) := (FiniteLaw.uniform X).expect (fun x => m x*W (pairScore (v,w) (φ x)))
  apply pair_const (JointRows.PaleyGauss.chi_neg_one h3) (m:=m') _ _ a.property b.property
  · intro α β hα v w
    unfold m'
    simp only [FiniteLaw.expect_uniform]
    congr 1
    rw [←(action α β hα).sum_comp]
    apply sum_congr rfl
    intro x _
    rw [hφ,hm]
    exact congrArg (fun t => m x*W t) (aff_score β hα (v,w) (φ x))
  · intro v w
    apply FiniteLaw.expect_congr
    intro x
    exact congrArg (fun t => m x*W t) (Tilt.score_swap_first (v,w) (φ x))

variable [Nonempty (PairT (ZMod p))]

noncomputable def mean (p : ℕ) [Fact p.Prime] [Nonempty (PairT (ZMod p))] (W : ℝ→ℝ) :=
  (pairLaw (F:=ZMod p)).expect (fun a => pairLaw.expect (fun b => W (pairScore a.val b.val)))

theorem ordered (h3 : p%4=3) (W : ℝ→ℝ) (a : PairT (ZMod p)) :
    pairLaw.expect (fun b => W (pairScore a.val b.val))=mean p W := by
  have all (b : PairT (ZMod p)) : pairLaw.expect (fun k => W (pairScore b.val k.val)) =
      pairLaw.expect (fun k => W (pairScore a.val k.val)) := by
    simpa only [pairLaw,one_mul] using row_const (X:=PairT (ZMod p)) h3 Subtype.val (fun _ => 1) W
      (fun _ β h => affPairEquiv (ne_zero_of_chi h) β) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) b a
  simp only [mean,all,FiniteLaw.expect_const]

theorem ordered_rev (h3 : p%4=3) (W : ℝ→ℝ) (a : PairT (ZMod p)) :
    pairLaw.expect (fun b => W (pairScore b.val a.val))=mean p W := by
  simpa only [pairScore_comm a.val] using ordered h3 W a

noncomputable def sigma (p : ℕ) :=
  (1-2/(p:ℝ))^2+(1/(p:ℝ))*(1-3/(p:ℝ))^2/(1-1/(p:ℝ))

theorem moments (hp : p≠2) :
    mean p id=1/(p:ℝ)*(1/Real.sqrt p) ∧ mean p (fun z => z^2)=sigma p := by
  have H := product_moments (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod p)≠2)
    (pairLaw (F:=ZMod p)) (pairLaw (F:=ZMod p)) id id (fun _ => rfl) (fun _ => rfl)
  simp only [FiniteLaw.expect_product,id_eq,ZMod.card] at H
  have hp' : (2:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).two_le
  refine ⟨H.1,H.2.trans ((sq_mean_eq_paper hp').trans ?_)⟩
  unfold sigma; ring

noncomputable def coefficientAt (p : ℕ) (τ t : ℝ) := τ+2*t*(1/p)*(1/Real.sqrt p)+t^2*sigma p

theorem polynomial (hp : p≠2) (τ t : ℝ) :
    mean p (fun z => τ+2*t*z+t^2*z^2)=coefficientAt p τ t := by
  obtain ⟨h,hs⟩ := moments (p:=p) hp
  unfold mean at h hs ⊢
  dsimp only [id_eq] at h
  simp only [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul,h,hs]
  unfold coefficientAt
  ring

omit [Nonempty (PairT (ZMod p))] [Fact p.Prime] in
theorem coefficient_lower (hp : 2≤p) (τ t : ℝ) (ht : 0≤t) :
    τ+t^2*(1-4/(p:ℝ)) ≤ coefficientAt p τ t := by
  have hq : 1/(p:ℝ)<1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1<p by omega))
  have s := pairScore_sq_mean_ge (by positivity : 0≤1/(p:ℝ)) hq
  have es : 1-4/(p:ℝ)≤ sigma p := by unfold sigma; convert s using 1 <;> ring
  have hlin : 0≤2*t*(1/(p:ℝ))*(1/Real.sqrt p) := by positivity
  unfold coefficientAt
  linarith only [hlin,mul_le_mul_of_nonneg_left es (sq_nonneg t)]

variable [Nonempty (CoreT (ZMod p))]

theorem core (h3 : p%4=3) (W : ℝ→ℝ) (side : Bool) (a : PairT (ZMod p)) :
    coreLaw.expect (fun C => rmass C^2*W (pairScore a.val (CoreFibre.corePair side C).val))=
      aNorm p^2*mean p W := by
  let k (a : PairT (ZMod p)) (C : CoreT (ZMod p)) :=
    rmass C^2*W (pairScore a.val (CoreFibre.corePair side C).val)
  have same (b : PairT (ZMod p)) : coreLaw.expect (k b)=coreLaw.expect (k a) := by
    apply row_const h3 _ (fun C => rmass C^2) W (fun _ β h => affCoreEquiv h β) _ _ b a
    · intro α β hα C
      cases side
      · exact congrArg Subtype.val (aPr_affine hα β C)
      · exact congrArg Subtype.val (cPr_affine hα β C)
    · intro α β hα C; rw [rmass_affine]
  have E : pairLaw.expect (fun b => coreLaw.expect (k b))=coreLaw.expect (k a) := by
    simp only [same,FiniteLaw.expect_const]
  change coreLaw.expect (k a)=_
  rw [←E,Cuts.expect_comm]
  simp only [FiniteLaw.expect_const_mul,ordered_rev h3,FiniteLaw.expect_mul_const]
  rw [aNorm,nrm_sq_expect]

theorem core_rev (h3 : p%4=3) (W : ℝ→ℝ) (side : Bool) (a : PairT (ZMod p)) :
    coreLaw.expect (fun C => rmass C^2*W (pairScore (CoreFibre.corePair side C).val a.val))=
      aNorm p^2*mean p W := by
  simpa only [pairScore_comm a.val] using core h3 W side a

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairMeans
