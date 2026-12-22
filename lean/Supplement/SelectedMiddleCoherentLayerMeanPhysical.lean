module

public import Supplement.SelectedMiddleCoherentLayerMeanProduct
public import Supplement.SelectedMiddleCoherentLayerFrameChart
public import Sarkozy.PositiveRoots.CoherentMeanOrder

/-! Restrict the joint 36-mean frame to the fifteen actual layer means.
Conditioning on six distinct labels costs at most the reciprocal of the
proved nine-collision gate. This yields a physical frame price of 5/(2p). -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.MeanFrame
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.PositiveRoots Sarkozy.PositiveRoots.CoherentFrame Sarkozy.SpectralC.TwoLabel
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Star (Index pairIdx)

def layerSupport (i : Fin 15) := meanSupport .layer i

def arm (i : Fin 6) : Index := if hi : i.val<3 then .inl ⟨i.val,hi⟩ else .inr (pairIdx ⟨i.val%3,Nat.mod_lt _ (by decide)⟩)
def codes : Fin 15→Fin 6 × Fin 6 := ![(0,4),(5,2),(4,0),(3,0),(4,2),(2,4),(4,4),(5,1),(1,5),(0,3),(1,3),(5,3),(2,5),(3,1),(3,5)]
def arms (i : Fin 15) : Index×Index := (arm (codes i).1,arm (codes i).2)
def activeArms : Fin 15 ↪ Index × Index := ⟨arms,by decide +kernel⟩

theorem split15 : ∀ i : Fin 15,
    let S := (roots (arms i).1).image (triBase false)
    let T := (roots (arms i).2).image (triBase true)
    layerSupport i=S∪T ∧ Disjoint S T := by
  intro i
  apply And.intro
  · exact (by decide +kernel : ∀ i : Fin 15,layerSupport i=(roots (arms i).1).image (triBase false) ∪ (roots (arms i).2).image (triBase true)) i
  · rw [Finset.disjoint_left]
    intro j
    exact (by decide +kernel : ∀ (i : Fin 15) (j : Fin 6),j∈(roots (arms i).1).image (triBase false) → j∉(roots (arms i).2).image (triBase true)) i _

variable {p : ℕ} [Fact p.Prime]

theorem mean_pair_chart (i : Fin 15) (x : L21.Half→ZMod p) :
    starMean (layerSupport i) (Matching.labels x)=meanPair (arms i) (charts x) := by
  rw [←starMean_expect_psi,meanPair]
  apply (fieldLaw p).expect_congr;intro t
  unfold StarMatrix.psi
  rw [(split15 i).1,prod_union (split15 i).2]
  have inj : ∀ b, Function.Injective (triBase b) := by decide +kernel
  rw [prod_image (inj false).injOn,prod_image (inj true).injOn]
  have verts : ∀ i : Fin 3,L21.v (triBase false i)=even i ∧ L21.v (triBase true i)=odd i := by decide +kernel
  change (∏ a∈roots (arms i).1,chiRe (t-x (L21.v (triBase false a))))*(∏ a∈roots (arms i).2,chiRe (t-x (L21.v (triBase true a))))=_
  simp only [fun j=>(verts j).1,fun j=>(verts j).2]
  rfl

theorem synthesis (hp : 2^24≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (u : Fin 15→ℝ) :
    (Frame.sixLaw hn).expect (fun x=>(∑ i,u i*starMean (layerSupport i) x)^2) ≤
      ((5/2:ℝ)*(p:ℝ)⁻¹)*(∑ i,u i^2) := by
  let nh := L21.cut.half_nonempty hn
  let ν := softLaw nh
  let W := fun (x : L21.Half→ZMod p)=>(∑ i,u i*starMean (layerSupport i) (Matching.labels x))^2
  have e : (L21.cut.halfLaw hn).expect W=(Frame.sixLaw hn).expect (fun x=>(∑ i,u i*starMean (layerSupport i) x)^2) := by
    rw [Frame.law_expect];simp only [W,Equiv.apply_symm_apply]
  rw [←e]
  obtain ⟨pos,law,gate⟩ := physical_half (by omega : 9<p) hn
  change 1-9*(1/(p:ℝ))≤Peyre.prob ν good at gate
  rw [law,Peyre.cond_expect]
  apply (div_le_iff₀ pos).mpr
  have remove : ν.expect (fun x=>Peyre.ind good x*W x)≤ν.expect W := by
    apply ν.expect_mono;intro x
    exact mul_le_of_le_one_left (sq_nonneg _) (Peyre.ind_le_one _ _)
  apply remove.trans
  let u' := Function.extend activeArms u (fun _=>0)
  have decomp (x : (Fin 3→ZMod p) × (Fin 3→ZMod p)) : (∑ a,u' a*meanPair a x)=(∑ i,u i*meanPair (arms i) x) :=
    sum_extend_zero activeArms u (fun a v=>v*meanPair a x) (fun a=>zero_mul _)
  have norm : (∑ a,u' a^2)=(∑ i,u i^2) := sum_extend_zero activeArms u (fun _ v=>v^2) (fun _=>by norm_num)
  have phys : W=(fun x=>(∑ a,u' a*meanPair a x)^2) ∘ charts := by
    funext x;simp only [W,Function.comp_apply,decomp,mean_pair_chart]
  rw [phys,soft_expect]
  apply (independent_synthesis (by omega) h3 w (triangle_nonempty nh) u').trans
  rw [norm]
  have rr := product_price (p:=p) hp
  have nonneg : 0≤(p:ℝ)⁻¹*(∑ i,u i^2) := mul_nonneg (by positivity) (sum_nonneg (fun _ _=>sq_nonneg _))
  have g := (mul_le_mul_of_nonneg_left gate (by norm_num : (0:ℝ)≤5/2))
  have pay := mul_le_mul_of_nonneg_right (rr.trans g) nonneg
  linarith only [pay]

theorem mean_analysis (hp : 2^24≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f : (Fin 6→ZMod p)→ℂ) :
    (∑ i : Fin 15,‖StarMatrix.meanStarAdj (Frame.sixLaw hn).weight (layerSupport i) f‖^2) ≤
      ((5/2:ℝ)*(p:ℝ)⁻¹)*∑ x,(Frame.sixLaw hn).weight x*‖f x‖^2 :=
  finiteFrame_complex_analysis (Frame.sixLaw hn) (fun i=>starMean (layerSupport i))
    (finiteFrame_analysis (Frame.sixLaw hn) _ (by positivity) (synthesis hp h3 w hn)) f

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.MeanFrame
