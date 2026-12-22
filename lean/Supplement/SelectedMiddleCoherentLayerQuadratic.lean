module

public import Supplement.SelectedMiddleCoherentLayerCovariance
public import Supplement.SelectedMiddleCoherentLayerDiagonalTerms
public import Sarkozy.PositiveRoots.CoherentOffdiagBound

/-! The complete physical soft quadratic comparison at the coherent tilt. The
upper bound 140000/p includes all 1,521 shared-label pairs, all 433 crossed
diagonal traces, the localized traces, and the diagonal holes. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots.CoherentFrame

private theorem list_form_bound {X I : Type*} [Fintype X] (μ : FiniteLaw X) (D : List I)
    (c : I→ℚ) (K : I→X→X→ℝ) (C : ℝ) (f g)
    (bd : ∀ i∈D, |kernelForm μ μ (K i) f g|≤C*nrm μ f*nrm μ g) :
    |kernelForm μ μ (fun x y=>(D.map fun i=>(c i:ℝ)*K i x y).sum) f g| ≤
      ((D.map fun i=>|c i|).sum:ℚ)*C*nrm μ f*nrm μ g := by
  rw [kernelForm_list]
  simp_rw [PositiveRoots.kernelForm_smul]
  apply (abs_map_sum _ _).trans
  calc _ ≤ (D.map (fun i=>|(c i:ℝ)| *(C*nrm μ f*nrm μ g))).sum := by
            apply List.sum_le_sum;intro i hi
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (bd i hi) (abs_nonneg _)
       _ = _ := by
         rw [List.sum_map_mul_right]
         simp only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_abs]
         ring

variable {p : ℕ} [Fact p.Prime]

noncomputable def offdiagSum (x y : L21.Half→ZMod p) :=
  ((dictionary39.product dictionary39).map fun st =>
    ((st.1.2*st.2.2 : ℚ):ℝ)*offdiagTraceProduct st.1.1 st.2.1 (L21.cut.glue x y)).sum

theorem crossed_sum_bound (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f g) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ (fun x y=>Cx.prodKer L21.cut x y*traceSum layerCrossedTraces x y) f g|
      ≤ (18590/(p:ℝ))*nrm μ f*nrm μ g := by
  intro μ
  let K := fun (sc : Support×ℚ) (x y : L21.Half→ZMod p)=>Cx.prodKer L21.cut x y*(trace sc.1 (L21.cut.glue x y)/(p:ℝ))
  have key := list_form_bound μ layerCrossedTraces Prod.snd K (4225/(p:ℝ)) f g (fun sc hsc=>by
    obtain ⟨b,hS,hS'⟩ := crossed_slices.1 sc hsc
    exact crossed_trace_form hp h3 w hn sc.1 b hS hS' f g)
  have eq x y : Cx.prodKer L21.cut x y*traceSum layerCrossedTraces x y =
      (layerCrossedTraces.map fun sc=>(sc.2:ℝ)*K sc x y).sum := by
    unfold traceSum dictionaryEval
    rw [←List.sum_map_mul_left]
    apply congrArg List.sum
    exact List.map_congr_left (fun sc _=>by dsimp only [K];ring)
  simp_rw [eq]
  rw [crossed_slices.2] at key
  exact key.trans_eq (by push_cast;ring)

private theorem pair_mass : ((dictionary39.product dictionary39).map (fun st=>|st.1.2*st.2.2|)).sum=169/25 := by
  decide +kernel

theorem offdiag_sum_bound (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f g) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ (fun x y=>Cx.prodKer L21.cut x y*offdiagSum x y) f g|
      ≤ (114244/(p:ℝ))*nrm μ f*nrm μ g := by
  intro μ
  let D := dictionary39.product dictionary39
  let K := fun (st : (Support×ℚ)×(Support×ℚ)) (x y : L21.Half→ZMod p)=>Cx.prodKer L21.cut x y*offdiagTraceProduct st.1.1 st.2.1 (L21.cut.glue x y)
  let c := fun (st : (Support×ℚ)×(Support×ℚ))=>st.1.2*st.2.2
  have key := list_form_bound μ D c K (16900/(p:ℝ)) f g (fun st hst=>by
    obtain ⟨hs,ht⟩ := List.mem_product.mp hst
    exact offdiag_pair_form hp h3 w four hn st.1 st.2 hs ht f g)
  have eq x y : Cx.prodKer L21.cut x y*offdiagSum x y=(D.map fun st=>(c st:ℝ)*K st x y).sum := by
    unfold offdiagSum
    rw [←List.sum_map_mul_left]
    apply congrArg List.sum
    exact List.map_congr_left (fun st _=>by dsimp only [K,c];ring)
  simp_rw [eq]
  have mass : (D.map fun st=>|c st|).sum=169/25 := pair_mass
  rw [mass] at key
  exact key.trans_eq (by push_cast;ring)

noncomputable def quadraticForm (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :=
  kernelForm (L21.cut.halfLaw hn) (L21.cut.halfLaw hn)
    (fun x y=>Cx.prodKer L21.cut x y*(traceScore x y^2-13/75))

theorem quadratic_form_bound (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f g) :
    let μ := L21.cut.halfLaw hn
    |quadraticForm hn f g| ≤ (140000/(p:ℝ))*nrm μ f*nrm μ g := by
  intro μ
  have e (x y : L21.Half→ZMod p) : traceScore x y^2=auxiliaryMean x y+offdiagSum x y := score_square_split dictionary39 (L21.cut.glue x y)
  have ek : (fun x y=>Cx.prodKer L21.cut x y*(traceScore (p:=p) x y^2-13/75)) =
      (fun x y=>(Cx.prodKer L21.cut x y*diagonalResidual x y+Cx.prodKer L21.cut x y*traceSum layerLocalPairs x y)+
        (Cx.prodKer L21.cut x y*traceSum layerCrossedTraces x y+Cx.prodKer L21.cut x y*offdiagSum x y)) := by
    funext x y;rw [e];unfold diagonalResidual;ring
  unfold quadraticForm
  rw [ek]
  simp only [PositiveRoots.Layer.kernelForm_add_kernel]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
  apply (add_le_add (add_le_add (residual_form hp h3 w hn f g) (local_trace_form hp w hn f g))
    (add_le_add (crossed_sum_bound hp h3 w hn f g) (offdiag_sum_bound hp h3 w four hn f g))).trans
  have n := mul_nonneg (mul_nonneg (show 0≤(p:ℝ)⁻¹ by positivity) (nrm_nonneg μ f)) (nrm_nonneg μ g)
  simp only [div_eq_mul_inv]
  linarith only [n]

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
