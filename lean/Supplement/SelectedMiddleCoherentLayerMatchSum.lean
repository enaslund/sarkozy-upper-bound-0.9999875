module

public import Supplement.SelectedMiddleCoherentLayerMatchExpansion
public import Supplement.SelectedMiddleCoherentLayerMatchFree
public import Supplement.SelectedMiddleCoherentLayerMatchSwap
public import Supplement.SelectedMiddleCoherentLayerLinearInput

/-! Sum all signed monomials of a single retained trace on the physical half
law, then sum the original dictionary coefficients. The term with the empty
edge mask is precisely the raw 39-trace score. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD Sarkozy.PartV Sarkozy.PartV.CoherentDictionary
open Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ} [Fact p.Prime]

theorem uniform_mask (hp : p≠2) (M : Finset (Fin 12)) (hm : M.Nonempty)
    (sc : Support × ℚ) (hs : sc∈dictionary39) :
    Bound (cube p (Fin 6)) (cube p (Fin 6)) (traced (mask M) (halfFeature false sc.1) (halfFeature true sc.1)) ((Real.sqrt p)⁻¹^3) := by
  rcases classify M hm sc hs with ⟨e,he,f,hf,sl,sr⟩|⟨i,j,hi,hj,hrow,hcol⟩
  · exact nonstar_bound hp M e f he hf sl sr sc hs
  · obtain ⟨e,he⟩ := hm
    exact free_bound hp _ _ _ i j hi hj hrow hcol (codeEdge e).1 (codeEdge e).2 (mask_iff.mpr ⟨e,he,rfl⟩)

theorem physical_mask (hp : 2^24≤p) (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (M : Finset (Fin 12)) (hm : M.Nonempty) (sc : Support × ℚ) (hs : sc∈dictionary39) :
    let μ := L21.cut.halfLaw hn
    Bound μ μ (fun x y=>monomial M x y*(Real.sqrt p*(trace sc.1 (L21.cut.glue x y)/(p:ℝ)))) (65/(p:ℝ)) := by
  intro μ f g
  let K := traced (p:=p) (mask M) (halfFeature false sc.1) (halfFeature true sc.1)
  have eq : (fun x y=>monomial M x y*(Real.sqrt p*(trace sc.1 (L21.cut.glue x y)/(p:ℝ)))) =
      fun x y=>(maskSign p M*Real.sqrt p)*K (labels x) (labels y) := by
    funext x y;rw [unit_trace];unfold monomial K traced;ring
  rw [eq,PositiveRoots.kernelForm_smul,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := transfer_cube hp w hn K (by positivity) (uniform_mask (by omega) M hm sc hs) f g
  have a := mul_le_mul_of_nonneg_right (maskSign_abs (p:=p) M) (Real.sqrt_nonneg (p:ℝ))
  rw [one_mul] at a
  have r : (Real.sqrt p)*(Real.sqrt p)⁻¹^3=(p:ℝ)⁻¹ := by
    have pos : 0<Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
    calc _=((Real.sqrt p)^2)⁻¹ := by field_simp
         _=_ := by rw [Real.sq_sqrt (Nat.cast_nonneg p)]
  apply (mul_le_mul a h (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq
  dsimp only [μ]
  rw [div_eq_mul_inv,←r]
  ring

private theorem bound_sum {X I : Type*} [Fintype X] (μ : FiniteLaw X) (s : Finset I) (K : I→X→X→ℝ) {c : ℝ}
    (hK : ∀ i∈s, Bound μ μ (K i) c) : Bound μ μ (fun x y=>∑ i∈s,K i x y) (s.card*c) := by
  intro f g
  have eq : kernelForm μ μ (fun x y=>∑ i∈s,K i x y) f g=∑ i∈s,kernelForm μ μ (K i) f g := by
    simp only [kernelForm,LinearMap.mk₂_apply,mul_sum,sum_mul]
    symm;rw [sum_comm]
    exact sum_congr rfl (fun _ _=>sum_comm)
  rw [eq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i hi=>hK i hi f g)).trans_eq
  simp only [sum_const,nsmul_eq_mul];ring

noncomputable def softenedTrace (S : Support) (x y : L21.Half→ZMod p) : ℝ :=
  (Cx.prodKer L21.cut x y-1)*(Real.sqrt p*(trace S (L21.cut.glue x y)/(p:ℝ)))

theorem one_trace_bound (hp : 2^24≤p) (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (sc : Support × ℚ) (hs : sc∈dictionary39) :
    Bound (L21.cut.halfLaw hn) (L21.cut.halfLaw hn) (softenedTrace sc.1) (266175/(p:ℝ)) := by
  have eq : softenedTrace (p:=p) sc.1=fun x y=>∑ M∈nonemptyMasks,
      monomial M x y*(Real.sqrt p*(trace sc.1 (L21.cut.glue x y)/(p:ℝ))) := by
    funext x y;rw [softenedTrace,physical_expansion,sum_mul]
  rw [eq]
  have h := bound_sum (L21.cut.halfLaw hn) nonemptyMasks _ (fun M hm=>physical_mask hp w hn M
    (nonempty_iff_ne_empty.mpr (mem_erase.mp hm).1) sc hs)
  rw [count_masks] at h
  convert h using 1;push_cast;ring

theorem linear_error (hp : 2^24≤p) (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :
    let μ := L21.cut.halfLaw hn
    Bound μ μ (fun x y=>(Cx.prodKer L21.cut x y-1)*traceScore x y) (692055/(p:ℝ)) := by
  intro μ f g
  have eq : (fun x y=>(Cx.prodKer L21.cut x y-1)*traceScore (p:=p) x y) =
      fun x y=>(dictionary39.map fun sc=>(sc.2:ℝ)*softenedTrace sc.1 x y).sum := by
    funext x y
    change (Cx.prodKer L21.cut x y-1)*(Real.sqrt p*(dictionary39.map fun sc=>(sc.2:ℝ)*(trace sc.1 (L21.cut.glue x y)/(p:ℝ))).sum)=_
    rw [←mul_assoc,←List.sum_map_mul_left]
    apply congrArg List.sum
    exact List.map_congr_left (fun sc _=>by unfold softenedTrace;ring)
  rw [eq,kernelForm_list]
  simp_rw [PositiveRoots.kernelForm_smul]
  apply (abs_map_sum _ _).trans
  have h : (dictionary39.map (fun sc=>|(sc.2:ℝ)*kernelForm μ μ (softenedTrace sc.1) f g|)).sum ≤
      (dictionary39.map (fun sc=>|(sc.2:ℝ)| *(266175/(p:ℝ)*nrm μ f*nrm μ g))).sum := by
    apply List.sum_le_sum;intro sc hsc
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (one_trace_bound hp w hn sc hsc f g) (abs_nonneg _)
  apply h.trans_eq
  rw [List.sum_map_mul_right]
  have mass := congrArg (fun x : ℚ=>(x:ℝ)) dictionary39_abs_sum
  simp only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat] at mass
  rw [mass];ring

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
