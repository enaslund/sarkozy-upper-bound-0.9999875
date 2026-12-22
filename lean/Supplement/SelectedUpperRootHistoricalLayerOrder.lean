module

public import Supplement.SelectedUpperRootHistoricalLowFactors
import all Supplement.SelectedUpperRootHistoricalCollisionOrder

/-! A single sorted envelope for all 1296 ordered pairs of pins on LL22.
The erased site and every incident merger enter the individual exponent. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Ordered.LayerOrder

open Finset Sarkozy.Extraction Sarkozy.F3Kernel Sarkozy.SpectralD Sarkozy.Labellings

private noncomputable abbrev vertex := chart .layer

private def t (i j u : Fin 36) : ℕ :=
  (support .layer u).card + (if internal .layer u i then 1 else 0) -
    (if internal .layer u i && cross .layer j u then 1 else 0) + ((earlier .layer u).erase i).card

set_option maxRecDepth 12000 in
private theorem actual (i j u : Fin 36) :
    collisionT (physical .layer).halfGraph (physical .layer).sgn (fun _ _ => rank .layer)
      (vertex i) (vertex j) (vertex u) = t i j u := by
  have H : ((earlier .layer u).erase i).map vertex.toEmbedding =
      rowsAdj (physical .layer).halfGraph (vertex u) ∩ collisionBefore (fun _ _ => rank .layer) (vertex i) (vertex j) (vertex u) := by
    ext v
    obtain ⟨v,rfl⟩ := vertex.surjective v
    simp only [mem_map_equiv,Equiv.symm_apply_apply,mem_erase,earlier,mem_filter,mem_univ,true_and,
      mem_inter,collisionBefore,rank,vertex,Equiv.symm_apply_apply,adj_true,ne_eq,EmbeddingLike.apply_eq_iff_eq]
    tauto
  have h := (card_map ..).symm.trans (congrArg Finset.card H)
  rw [collisionT,t,(cards .layer u).2,h]
  simp only [Bool.and_eq_true,adj_true,cross_true,vertex]

private def sites (i : Fin 36) := (List.finRange 36).erase i
private def counts (i j : Fin 36) := (sites i).map (t i j)
private def insertAt (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y::ys => if x≤y then x::y::ys else y::insertAt x ys

private theorem insert_perm (x : ℕ) (ys : List ℕ) : (insertAt x ys).Perm (x::ys) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertAt
    split
    · rfl
    · exact (ih.cons y).trans (.swap _ _ _)

private def arrange : List ℕ → List ℕ
  | [] => []
  | y::ys => insertAt y (arrange ys)

private theorem perm (l : List ℕ) : (arrange l).Perm l := by
  induction l with
  | nil => rfl
  | cons y ys ih => exact (insert_perm y _).trans (ih.cons y)

private def sorted (i j : Fin 36) := arrange (counts i j)

def bound : List ℕ :=
  [11,12,12,12,13,13,13,13,13,14,14,14,15,15,15,15,16,16,16,16,16,16,17,17,17,17,18,18,18,18,18,19,19,19,20]

private def test : List ℕ → List ℕ → Bool
  | [],[] => true
  | x::xs,y::ys => decide (x≤y) && test xs ys
  | _,_ => false

private theorem tested {a b : List ℕ} (h : test a b=true) : List.Forall₂ (·≤·) a b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [test]
  | cons x xs ih =>
    cases b with
    | nil => simp [test] at h
    | cons y ys =>
      simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
      exact .cons h.1 (ih h.2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem dominates (i j : Fin 36) : List.Forall₂ (·≤·) (sorted i j) bound := by
  exact tested ((by decide +kernel : ∀ a b : Fin 36,test (sorted a b) bound=true) i j)

def product (q : ℚ) : ℚ := (bound.map (fun t => 1+Low.err q t 72)).prod

private theorem monotone {p : ℕ} (q : ℚ) (hq : Sarkozy.SpectralC.rp p ≤ (q:ℝ)) {a b : List ℕ}
    (h : List.Forall₂ (·≤·) a b) :
    (a.map (fun t => 1+coarseError t (p:ℝ) 72)).prod ≤ (b.map (fun t => 1+(Low.err q t 72:ℝ))).prod := by
  induction h with
  | nil => rfl
  | cons ht _ ih =>
    simp only [List.map_cons,List.prod_cons]
    apply mul_le_mul (add_le_add_right ((coarseError_mono (by norm_num) ht).trans (Low.err_bound q hq _ 72)) 1) ih
    · apply List.prod_nonneg
      intro x hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      exact add_nonneg zero_le_one (coarseError_nonneg (by norm_num) _)
    · exact add_nonneg zero_le_one (Low.error_nonneg q hq _ 72)

theorem pair {p : ℕ} (q : ℚ) (hq : Sarkozy.SpectralC.rp p≤(q:ℝ)) (i j : Site .layer) :
    ∏ v ∈ univ.erase i,(1+coarseError (collisionT (physical .layer).halfGraph (physical .layer).sgn
      (fun _ _ => rank .layer) i j v) p 72) ≤ (product q:ℝ) := by
  obtain ⟨a,rfl⟩ := vertex.surjective i
  obtain ⟨b,rfl⟩ := vertex.surjective j
  let f t := 1+coarseError t (p:ℝ) 72
  let g (v : Site .layer) := f (collisionT (physical .layer).halfGraph (physical .layer).sgn (fun _ _ => rank .layer) (vertex a) (vertex b) v)
  have hm : (univ.erase a).map vertex.toEmbedding=univ.erase (vertex a) := by rw [map_erase]; simp
  calc _ = ∏ v ∈ univ.erase a,f (t a b v) := by
          change (univ.erase (vertex a)).prod g = _
          rw [←hm,Finset.prod_map]
          simp only [Equiv.toEmbedding_apply,actual]
       _ = ((counts a b).map f).prod := by
          have ht := (by decide +kernel : ∀ a : Fin 36,(sites a).toFinset = univ.erase a ∧ (sites a).Nodup) a
          have h := List.prod_toFinset (fun v => f (t a b v)) ht.2
          simpa only [counts,List.map_map,Function.comp_def,ht.1] using h
       _ = ((sorted a b).map f).prod := (List.Perm.prod_eq ((perm _).map f)).symm
       _ ≤ _ := by
          have hp := monotone q hq (dominates a b)
          simpa only [product,Rat.cast_list_prod,List.map_map,Function.comp_def,Rat.cast_add,Rat.cast_one] using hp

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Ordered.LayerOrder
