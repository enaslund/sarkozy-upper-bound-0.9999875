module

public import Supplement.SelectedMiddleL20TiltCubicMarkedSlices
public import Supplement.SelectedMiddleL20TiltSpikes

/-! Bounding the full complementary linear form. Away from exact coincidence of the
two unordered pairs the score is at most three. The exceptional pairs have mass at
most `3/p²` and use the pointwise rectangle bound `256`. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber

open Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur
open Sarkozy.SpectralC (rp)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

omit [Nonempty (CoreT (ZMod p))] in
private theorem rc_bounded (h3 : p%4=3) (c : CoreT (ZMod p)) (a : PairT (ZMod p)) : |Rc c a|≤256 := by
  have b (k : PairT (ZMod p)) : 0≤Rk c k ∧ Rk c k≤256 := by
    have z := Rk_sq (JointRows.PaleyGauss.chi_neg_one h3) c k
    constructor <;> nlinarith only [z,sq_nonneg (Rk c k),sq_nonneg (Rk c k-256)]
  have m0 : 0≤rmass c := pairLaw.expect_nonneg (fun k=>(b k).1)
  have m1 : rmass c≤256 := (pairLaw.expect_mono (fun k=>(b k).2)).trans_eq (pairLaw.expect_const _)
  unfold Rc; rw [abs_le]; constructor <;> linarith only [(b a).1,(b a).2,m0,m1]

omit [Nonempty (PairT (ZMod p))] in
private theorem marked_pair (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (a b : PairT (ZMod p)) :
    |pairScoreK a b|≤3+(rp p)⁻¹*(if matchPair a b then 1 else 0) := by
  let x : Full p := (Classical.ofNonempty,a)
  let y : Full p := (Classical.ofNonempty,b)
  by_cases ma : matchPair a b
  · simp only [ma,ite_true,mul_one]
    have s : spike 1 x y := ma
    have e : |pairScoreK a b|≤Real.sqrt p := abs_score_spike 1 x y s
    unfold rp; rw [inv_inv]; linarith
  · simp only [ma,ite_false,mul_zero,add_zero]
    have ns : ¬spike 1 x y := ma
    have e : |pairScoreK a b|≤2+1/Real.sqrt p :=
      abs_score_ordinary 1 x y h3 (weilBound_of_target w p (by omega)) ns
    have r := (small_of_prime hp).2
    rw [one_div] at e
    linarith only [e,r]

private theorem marked_budget {A B : Type*} [Fintype A] [Fintype B] (hp : 2^30≤p) (h3 : p%4=3)
    (w : Target.Weil) (α : FiniteLaw A) (β : FiniteLaw B) (R : A→B→ℝ) (obj : A→PairT (ZMod p))
    (marg : ∀ g, α.expect (fun a=>g (obj a))=pairLaw.expect g)
    (op : ∀ f, nrm α (recOp β R f)≤(6*rp p)*nrm β f) (point : ∀ a b, |R a b|≤256)
    (a : PairT (ZMod p)) (f : B→ℝ) :
    α.expect (fun b=>|pairScoreK a (obj b)| * (recOp β R f b)^2)≤(114*(p:ℝ)⁻¹)*nrm β f^2 := by
  let r := rp p
  have rr : 0<r := (small_of_prime hp).1
  have sq : r^2=(p:ℝ)⁻¹ := by dsimp [r,rp]; rw [inv_pow,Real.sq_sqrt (by positivity)]
  have p3 : 3≤(p:ℝ) := by exact_mod_cast (show 3≤p by omega)
  have rare : α.expect (fun b=>if matchPair a (obj b) then (1:ℝ) else 0)≤3*r^4 := by
    rw [marg (fun b : PairT (ZMod p)=>if matchPair a b then 1 else 0)]
    apply (matched_mass a).trans
    rw [show r^4=(r^2)^2 by ring,sq,inv_pow,div_le_iff₀ (by nlinarith only [p3] : 0<(p:ℝ)*((p:ℝ)-1))]
    field_simp
    linarith only [p3]
  have h := marked_slice α β R (fun b=>pairScoreK a (obj b)) (fun b=>matchPair a (obj b))
    (by norm_num : (0:ℝ)≤256) (by norm_num : (0:ℝ)≤3) (inv_nonneg.mpr rr.le) op point
    (fun b=>marked_pair hp h3 w a (obj b)) rare f
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change 3*(6*r)^2+r⁻¹*(3*r^4)*256^2≤114*(p:ℝ)⁻¹
  rw [←sq]
  have bound := mul_le_mul_of_nonneg_right (small_of_prime hp).2 (sq_nonneg r)
  change r*r^2≤(1/32768)*r^2 at bound
  have can : r⁻¹*(3*r^4)=3*r^3 := by field_simp
  rw [can]
  linarith only [bound]

theorem centered_form_bound (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (F : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) centeredLinear F F|≤114*(p:ℝ)⁻¹*nrm (fullLaw p) F^2 := by
  let μ := coreLaw (F:=ZMod p)
  let β := pairLaw (F:=ZMod p)
  let ν := fullLaw p
  let A := kernelForm ν ν
  let cost := 114*(p:ℝ)⁻¹*nrm ν F^2
  have d := Uniform.primeRange (show 2^24≤p by omega)
  have rr : 0≤rp p := (small_of_prime hp).1.le
  have price : rectPrice p≤6*rp p := by
    have b := d.rectangle h3 ao
    have s := pow_le_pow_left₀ rr (small_of_prime hp).2 2
    have c : Uniform.leading+11200*(rp p)^2≤6 := by norm_num [Uniform.leading] at *; linarith only [s]
    change rectPrice p≤rp p*(Uniform.leading+11200*(rp p)^2) at b
    exact b.trans ((mul_le_mul_of_nonneg_left c rr).trans_eq (mul_comm _ _))
  have op (v) : nrm μ (recOp β Rc v)≤(6*rp p)*nrm β v :=
    (rectangle_bound (by omega) h3 w four v).trans (mul_le_mul_of_nonneg_right price (nrm_nonneg _ _))
  have adj := nrm_recAdj_le μ β (Rc (F:=ZMod p)) (show 0≤6*rp p by positivity) op
  have core (s : Bool) : |A (fun x y=>centeredSwap x y*coreCross s x.1 y.1) F F|≤cost := by
    apply marked_rows μ β Rc (coreCross s)
    · intro c f
      exact marked_budget hp h3 w μ β Rc (CoreFibre.corePair (!s)) (PairTransform.projected h3 (!s))
        op (rc_bounded h3) (CoreFibre.corePair s c) f
    · intro d f
      have cs := marked_budget hp h3 w μ β Rc (CoreFibre.corePair s) (PairTransform.projected h3 s)
        op (rc_bounded h3) (CoreFibre.corePair (!s) d) f
      simpa only [coreCross,pairScoreK,pairScore_comm (CoreFibre.corePair (!s) d).val] using cs
  have priv : |A (fun x y=>centeredSwap x y*pairScoreK x.2 y.2) F F|≤cost := by
    let R := fun (a : PairT (ZMod p)) c=>Rc c a
    let G := fun x : PairT (ZMod p)×CoreT (ZMod p)=>F (x.2,x.1)
    have reg (a : PairT (ZMod p)) (f) := marked_budget hp h3 w β μ R id (fun _=>rfl) adj
      (fun a c=>rc_bounded h3 c a) a f
    have b := marked_rows β μ R pairScoreK (fun a f=>reg a f) (fun a f=>by simpa only [id_eq,pairScoreK,pairScore_comm a.val] using reg a f) G
    have e : (fun x y : PairT (ZMod p)×CoreT (ZMod p)=>centeredSwap (x.2,x.1) (y.2,y.1)*pairScoreK x.1 y.1)=
        fun x y=>R x.1 y.2*R y.1 x.2*pairScoreK x.1 y.1 := by funext x y; unfold centeredSwap R; ring
    change |kernelForm (μ.product β) (μ.product β) _ F F|≤_
    rw [kernelForm_prodComm]
    change |kernelForm (β.product μ) _ (fun x y=>centeredSwap (x.2,x.1) (y.2,y.1)*pairScoreK x.1 y.1) G G|≤_
    rw [e]
    simpa only [G,nrm_prodComm,cost,ν,fullLaw,μ,β] using b
  let T (j : Fin 3) (x y : Full p) := centeredSwap x y*score j x y
  have e : centeredLinear (p:=p)=fun x y=>(1/3:ℝ)*(T 0 x y+T 1 x y+T 2 x y) := by
    funext x y; unfold centeredLinear etaBar T; simp only [Fin.sum_univ_three]; ring
  rw [e,kernelForm_smul,Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel]
  have c0 : |A (T 0) F F|≤cost := core false
  have c1 : |A (T 1) F F|≤cost := priv
  have c2 : |A (T 2) F F|≤cost := core true
  change |(1/3:ℝ)*(A (T 0) F F+A (T 1) F F+A (T 2) F F)|≤cost
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/3)]
  have z := (abs_add_le _ (A (T 2) F F)).trans (add_le_add_left (abs_add_le (A (T 0) F F) (A (T 1) F F)) _)
  linarith only [z,c0,c1,c2]

theorem centered_lower_verified (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (F : Full p→ℝ) :
    -1715*(p:ℝ)⁻¹*nrm (fullLaw p) (H F)^2 ≤ kernelForm (fullLaw p) (fullLaw p) centeredLinear (H F) (H F) := by
  have h := (abs_le.mp (centered_form_bound hp h3 w ao four (H F))).1
  have q : 0≤(p:ℝ)⁻¹*nrm (fullLaw p) (H F)^2 := by positivity
  linarith only [h,q]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
