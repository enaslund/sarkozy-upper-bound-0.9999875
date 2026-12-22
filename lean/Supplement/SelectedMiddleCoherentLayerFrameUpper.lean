module

public import Supplement.SelectedMiddleCoherentLayerFrameUpperData
public import Supplement.SelectedMiddleCoherentLayerFrameChart

/-! The absolute Schur norm of the layer coefficient matrix is at most three.
Combining this with the actual graph analysis frame gives the upper order
of every nonconstant auxiliary mode. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
open Finset Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.SpectralD.StarMatrix Sarkozy.PositiveRoots Sarkozy.PositiveRoots.CoherentFrame
open Sarkozy.PositiveRoots.CoherentOldChamber (index embedding)

private theorem cast_abs (z : ℤ) : (z.natAbs:ℝ)=|(z:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]

theorem upper_entry {t : ℝ} (h0 : 0≤t) (h1 : t≤12/5) (a b : Feature) :
    ‖matI (leading0 .layer t) (leading1 .layer) a b‖≤(upperPrice (index a) (index b):ℝ)/5 := by
  let i := index a
  let j := index b
  let R := CoherentEndpoint.starReal .layer i j
  let I' := CoherentEndpoint.starImag .layer i j
  let N := CoherentMean.layerNumerator i j
  have cost : (upperPrice i j:ℝ)=5*(|(R:ℝ)|+|(I':ℝ)|)+|(N:ℝ)| := by
    simp only [upperPrice,←numerator_keys,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,cast_abs];rfl
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [matI,Complex.add_re,Complex.ofReal_re,Complex.I_mul_re,Complex.ofReal_im,neg_zero,add_zero,
    Complex.add_im,Complex.I_mul_im,zero_add]
  change |(R:ℝ)+CoherentParameters.strength t*(N:ℝ)/15|+|(I':ℝ)|≤(upperPrice i j:ℝ)/5
  rw [cost]
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_div,abs_mul,abs_of_nonneg (CoherentParameters.strength_nonneg h0),abs_of_pos (by norm_num : (0:ℝ)<15)]
  have b := mul_le_mul_of_nonneg_right ((CoherentParameters.strength_le_endpoint h1).trans (by norm_num : (12000/5021:ℝ)≤3)) (abs_nonneg (N:ℝ))
  linarith only [b]

set_option maxHeartbeats 1500000 in
theorem upper_norm {t : ℝ} (h0 : 0≤t) (h1 : t≤12/5) :
    NormLe (matI (leading0 .layer t) (leading1 .layer)) 3 := by
  let B := fun a b : Feature=>(upperPrice (index a) (index b):ℝ)/5
  apply normLe_schur _ B (fun _ _=>by unfold B;positivity)
    (fun a b=>by unfold B;rw [upper_symm (index a) (index b)]) (upper_entry h0 h1)
  intro a
  have m : (∑ b : Feature,upperPrice (index a) (index b))≤15 := by
    calc _ = ∑ j∈univ.map embedding,upperPrice (index a) j := by rw [sum_map];rfl
         _ ≤ ∑ j,upperPrice (index a) j := sum_le_sum_of_subset (subset_univ _)
         _ ≤ _ := upper_rows (index a)
  dsimp only [B]
  rw [←sum_div]
  have h : (∑ b : Feature,(upperPrice (index a) (index b):ℝ))≤15 := by exact_mod_cast m
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤5)).trans_eq (by norm_num)

variable {p : ℕ} [Fact p.Prime]

theorem upper_nonconstant (hp : 4096≤p) (h3 : p%4=3) (w : Labellings.WeilBound (ZMod p))
    (hn : (Labellings.injLabellings (ZMod p) graph21).Nonempty)
    {t : ℝ} (h0 : 0≤t) (h1 : t≤12/5) (f : (Fin 6→ZMod p)→ℂ) :
    (leadingForm .layer t (graphWeight graph21 hn) f).re ≤
      (rp p*3*(1+434*rp p))*∑ x,graphWeight graph21 hn x*‖f x‖^2 := by
  let A := featAdj (graphWeight graph21 hn) (supports (Fin 6)) f
  have b := norm_blockForm_le (by omega : p≠2) h3 (leading0 .layer t) (leading1 .layer)
    (by norm_num : (0:ℝ)≤3) (upper_norm h0 h1) A A (meanC_featAdj _ _ _)
  have en : 0≤∑ i,l2sq (A i) := sum_nonneg (fun _ _=>l2sq_nonneg _)
  rw [mul_assoc,Real.mul_self_sqrt en] at b
  have B := graph_analysis w hp h3 graph21 hn degree21 f
  rw [leadingForm,Complex.re_ofReal_mul]
  apply (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans b) (rp_nonneg (p:=p))).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B (by norm_num : (0:ℝ)≤3)) (rp_nonneg (p:=p))).trans_eq (by ring)

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
