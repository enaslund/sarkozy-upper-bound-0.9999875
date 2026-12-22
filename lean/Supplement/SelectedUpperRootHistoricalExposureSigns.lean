module

public import Supplement.SelectedUpperRootHistoricalExposureGates
public import Supplement.SelectedUpperRootHistoricalExposurePaley
public import Supplement.SelectedUpperRootHistoricalExposureCounts

/-! Add one prescribed oriented edge and its injectivity condition to an
actual one-coordinate fibre of the partial labelling. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
open Finset Sarkozy.Labellings Sarkozy.SpectralC
open DegreeBounds
variable {W : Type*} [Fintype W] [DecidableEq W] {p : ℕ} [Fact p.Prime]

theorem adm_insert (G : OrientedGraph W) (A : Finset W) (k j : W) (hk : k∉A)
    (he : (k,j)∈G.E ∨ (j,k)∈G.E) (z : W→ZMod p) (a : ZMod p) :
    (vertexAdmissible G A z j).filter (fun b=>quadraticChar (ZMod p) (b-a)=edgeSign (p:=p) G k j) =
       vertexAdmissible G (insert k A) (Function.update z k a) j := by
  classical
  have hag (w : W) (hw : w∈A) : Function.update z k a w=z w := Function.update_of_ne (fun (e:w=k)=>hk (e ▸ hw)) _ _
  have him : (insert k A).image (Function.update z k a)=insert a (A.image z) := by rw [image_insert,Function.update_self,image_congr hag]
  ext b
  simp only [vertexAdmissible,mem_filter,mem_univ,true_and,him,mem_insert,not_or,forall_eq_or_imp,Function.update_self]
  constructor
  · rintro ⟨⟨hA,hin,hout⟩,hs⟩
    obtain ⟨hi,ho⟩ := (sign_iff G k j he b a).mp hs
    exact ⟨⟨sign_ne G k j hs,hA⟩,⟨hi,fun w hw hh=>by rw [hag _ hw]; exact hin w hw hh⟩,
      ⟨ho,fun w hw hh=>by rw [hag _ hw]; exact hout w hw hh⟩⟩
  · rintro ⟨⟨_,hA⟩,⟨hi,hin⟩,ho,hout⟩
    exact ⟨⟨hA,fun w hw hh=>by rw [←hag _ hw]; exact hin w hw hh,
      fun w hw hh=>by rw [←hag _ hw]; exact hout w hw hh⟩,(sign_iff G k j he b a).mpr ⟨hi,ho⟩⟩

omit [Fact p.Prime] in
theorem different_lower (B : Finset (ZMod p)) (hB : (p:ℝ)≤560000*B.card) (hp : 2^52≤p) (a : ZMod p) :
    100/101≤different B a := by
  have hp' : (2:ℝ)^52≤p := by exact_mod_cast hp
  have hb : (0:ℝ)<B.card := by linarith
  have he : (B.card:ℝ)-1≤(B.erase a).card := by
    by_cases ha : a∈B
    · have h : ((B.erase a).card:ℝ)+1=B.card := by exact_mod_cast card_erase_add_one ha
      linarith
    · rw [erase_eq_of_notMem ha]; linarith
  unfold different
  rw [le_div_iff₀ hb]
  linarith

theorem sign_price (i : I) (hp : HistoricalGrid.floor (stage i)≤p) (hw : WeilBound (ZMod p))
    (G : OrientedGraph W) (A : Finset W) (k j : W) (hk : k∉A) (hj : j∉insert k A)
    (he : (k,j)∈G.E ∨ (j,k)∈G.E) (z : W→ZMod p) (hf : Feasible (ZMod p) G A z) (a : ZMod p)
    (ha : a∉A.image z) (hn : (insert k A).card≤72)
    (h19 : nbrCount G A j=19) (h20 : nbrCount G (insert k A) j=20) :
    signMass (vertexAdmissible G A z j) (edgeSign (p:=p) G k j) a ≤ 5/8*different (vertexAdmissible G A z j) a := by
  have hag (w : W) (hw' : w∈A) : Function.update z k a w=z w := Function.update_of_ne (fun (e:w=k)=>hk (e ▸ hw')) _ _
  have hinj : Set.InjOn (Function.update z k a) (↑(insert k A) : Set W) := by
    intro u hu v hv heq
    by_cases huk : u=k
    · subst u
      by_cases hvk : v=k
      · exact hvk.symm
      have hvm := (mem_insert.mp hv).resolve_left hvk
      rw [Function.update_self,hag _ hvm] at heq
      exact (ha (mem_image.mpr ⟨_,hvm,heq.symm⟩)).elim
    · have hum := (mem_insert.mp hu).resolve_left huk
      by_cases hvk : v=k
      · subst v
        rw [Function.update_self,hag _ hum] at heq
        exact (ha (mem_image.mpr ⟨_,hum,heq⟩)).elim
      have hvm := (mem_insert.mp hv).resolve_left hvk
      rw [hag _ hum,hag _ hvm] at heq
      exact hf.1 _ hum _ hvm heq
  have hnew := new_card i hp hw G _ hn j hj _ hinj h20
  have hB := base_card i hp hw G A ((card_le_card (subset_insert k A)).trans hn) j z hf h19
  have hp52 := (HistoricalGrid.floor52 (stage i)).trans hp
  have hp' : (2:ℝ)^52≤p := by exact_mod_cast hp52
  have hb : (0:ℝ)<(vertexAdmissible G A z j).card := by linarith
  have hbase := different_lower _ hB hp52 a
  apply le_trans _ (mul_le_mul_of_nonneg_left hbase (by norm_num : (0:ℝ)≤5/8))
  unfold signMass
  rw [adm_insert G A k j hk he z a,div_le_iff₀ hb]
  linarith only [hB,hnew,hp']

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
