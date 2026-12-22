module

public import Supplement.SelectedMiddleCoherentLayerRectangle
public import Supplement.SelectedMiddleCoherentLayerCollisionScore

/-! The soft fixed-chart operator has norm at most 260. This coarse uniform
bound suffices for the auxiliary-diagonal deleted evaluations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD

variable {p : ℕ} [Fact p.Prime]

theorem prodKer_nonnegative (x y : L21.Half→ZMod p) : 0≤Cx.prodKer L21.cut x y :=
  prod_nonneg (fun _ _ => (Sarkozy.Extraction.coverRow_one_add_chi _).1)

private theorem injectiveTriangle_nonneg (x y : Triple p) : 0 ≤ injectiveTriangle x y := by
  unfold injectiveTriangle
  split
  · exact (triangle_range _ _).1
  · rfl

private theorem triangle_mean_le (hp : 2^45≤p) (h3 : p%4=3) (x : Triple p) :
    (triLaw p).expect (injectiveTriangle x) ≤ 2 := by
  by_cases hx : Function.Injective x
  · have bound := (triLaw p).expect_mono (f:=injectiveTriangle x) (g:=triangleKernel x) (fun y=>by
      unfold injectiveTriangle;split
      · rfl
      · exact (triangle_range _ _).1)
    rw [triangle_row_mean h3 x hx] at bound
    have hq := (prime_radius hp).2.2.1
    refine bound.trans ?_
    calc _ ≤ (1+(Q:ℝ))^3 := by gcongr
         _ ≤ _ := by norm_num [Q]
  · have e : injectiveTriangle x=fun _=>0 := by funext y;simp [injectiveTriangle,hx]
    rw [e,FiniteLaw.expect_const];norm_num

theorem soft_norm (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f g) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ (Cx.prodKer L21.cut) f g|≤260*nrm μ f*nrm μ g := by
  intro μ
  let A := injectiveTriangle (p:=p)
  let K := fun (x y : Triple p×Triple p) => A x.1 y.2*A y.1 x.2
  have nonneg (x y : Triple p × Triple p) : 0≤K x y := mul_nonneg (injectiveTriangle_nonneg _ _) (injectiveTriangle_nonneg _ _)
  have sym (x y : Triple p × Triple p) : K x y=K y x := mul_comm _ _
  have row (x : Triple p × Triple p) : (twinLaw p).expect (K x)≤4 := by
    change ((triLaw p).product (triLaw p)).expect _≤_
    rw [FiniteLaw.expect_product]
    change (triLaw p).expect (fun a=>(triLaw p).expect (fun b=>A x.1 b*A a x.2))≤_
    simp_rw [FiniteLaw.expect_mul_const,FiniteLaw.expect_const_mul]
    have rev (a) : A a x.2=A x.2 a := injectiveTriangle_symmetric _ _
    simp_rw [rev]
    have u := (triLaw p).expect_nonneg (injectiveTriangle_nonneg x.2)
    exact (mul_le_mul (triangle_mean_le hp h3 x.1) (triangle_mean_le hp h3 x.2) u (by norm_num)).trans_eq (by norm_num)
  have cb (F G) : |kernelForm (twinLaw p) (twinLaw p) K F G|≤4*nrm (twinLaw p) F*nrm (twinLaw p) G :=
    L20.Tilted.Coherent.bilinear _ _ sym (fun H=>Sarkozy.L20Cap.schur_test _ K nonneg sym (fun x _=>row x) H) F G
  have h := triangle_transport hp w hn false true K (by norm_num) cb f g
  have e : kernelForm μ μ (Cx.prodKer L21.cut) f g =
      kernelForm μ μ (fun x y=>K (triangleChart false x) (triangleChart true y)) f g := by
    apply kernelForm_support;intro x y hx hy
    exact crossed_product false x y (Spectral.injective_of_halfLaw_ne_zero L21.cut hn hx)
      (Spectral.injective_of_halfLaw_ne_zero L21.cut hn hy)
  rw [e]
  exact h.trans_eq (by ring)

theorem dominated_support {X : Type*} [Fintype X] (μ : FiniteLaw X) (K L : X→X→ℝ)
    (hL : ∀ x y,0≤L x y) (bound : ∀ x y,μ.weight x≠0 → μ.weight y≠0 → |K x y|≤L x y) (f g) :
    |kernelForm μ μ K f g|≤kernelForm μ μ L (fun x=>|f x|) (fun x=>|g x|) := by
  let k := fun x y=> if μ.weight x≠0 ∧ μ.weight y≠0 then K x y else 0
  have e : kernelForm μ μ K f g=kernelForm μ μ k f g := by
    apply kernelForm_support;intro x y hx hy
    simp [k,hx,hy]
  rw [e]
  exact dominated_form μ _ _ (fun x y=>by
    dsimp only [k]
    split_ifs with h
    · exact bound x y h.1 h.2
    · simpa only [abs_zero] using hL x y) f g

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
