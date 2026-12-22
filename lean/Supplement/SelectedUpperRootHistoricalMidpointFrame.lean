module

public import Supplement.SelectedUpperRootFrameSynthesis
public import Supplement.SelectedUpperRootHistoricalMidpointSquare
public import Supplement.SelectedUpperRootFrameCoefficient
import all Supplement.SelectedUpperRootFrameCoefficient
import all Supplement.SelectedUpperRootSparseFrame

/-! A smaller Gram frame for both root cuts. The supports in the intersection
of two paired physical neighbourhoods contribute to just one feature. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.MidpointFrame
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Extraction Sarkozy.Labellings Sarkozy.SpectralD.StarMatrix
open scoped BigOperators ComplexConjugate

def arms : Cut → ℕ | .chamber => 9 | .layer => 18

def first : (c : Cut) → Fin (arms c) → Fin 36
  | .chamber => (#v[0,2,4,6,8,10,12,14,16]).get
  | .layer => (#v[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]).get

def second : (c : Cut) → Fin (arms c) → Fin 36
  | .chamber => (#v[30,34,32,26,24,28,18,20,22]).get
  | .layer => (#v[21,22,23,18,19,20,27,28,29,24,25,26,33,34,35,30,31,32]).get

def count : Cut → ℕ | .chamber => 36036 | .layer => 32292

private def size (c : Cut) (i : Fin (arms c)) : ℕ :=
  let A := neighbourhood (table c) (first c i)
  let B := neighbourhood (table c) (second c i)
  2^A.card+2^B.card-2^(A∩B).card

private theorem covers (c : Cut) : ∀ j : Fin 36,∃ z : Fin (arms c),
    neighbourhood (table c) j=neighbourhood (table c) (first c z) ∨
    neighbourhood (table c) j=neighbourhood (table c) (second c z) := by cases c <;> decide +kernel

private theorem total (c : Cut) : 36+∑ i,size c i ≤ count c := by cases c <;> decide +kernel

private theorem cardinal {V : Type*} [DecidableEq V] (A B : Finset V) :
    (A.powerset ∪ B.powerset).card=2^A.card+2^B.card-2^(A∩B).card := by
  have h : A.powerset∩B.powerset=(A∩B).powerset := by ext S; simp
  have e := card_union_add_card_inter A.powerset B.powerset
  rw [h,card_powerset,card_powerset,card_powerset] at e
  omega

theorem dimension (c : Cut) : Fintype.card (Index c) ≤ count c := by
  let N := (physical c).Nset
  let V (i : Fin 36) := N ((code c).symm i)
  have ht (i : Fin 36) : (V i).map (code c).toEmbedding=neighbourhood (table c) i := by
    simp only [V,N,tab_neighbours,Equiv.apply_symm_apply]
  let fam (i : Fin (arms c)) := (V (first c i)).powerset∪(V (second c i)).powerset
  have hs : pairs c ⊆ univ.biUnion fam := by
    intro S hS
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp (mem_filter.mp hS).1
    obtain ⟨i,hi⟩ := covers c (code c u)
    refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
    rcases hi with hi|hi
    · apply mem_union_left
      have h : N u=V (first c i) := map_injective (code c).toEmbedding ((tab_neighbours c u).trans (hi.trans (ht _).symm))
      exact h ▸ hu
    · apply mem_union_right
      have h : N u=V (second c i) := map_injective (code c).toEmbedding ((tab_neighbours c u).trans (hi.trans (ht _).symm))
      exact h ▸ hu
  have hc (i : Fin (arms c)) : (fam i).card=size c i := by
    have hcard (j : Fin 36) : (V j).card=(neighbourhood (table c) j).card :=
      (card_map ..).symm.trans (congrArg Finset.card (ht j))
    have hi : (V (first c i)∩V (second c i)).card=
        (neighbourhood (table c) (first c i)∩neighbourhood (table c) (second c i)).card := by
      rw [← ht,← ht,← map_inter,card_map]
    simp only [fam,cardinal,size,hcard,hi]
  have h := (card_le_card hs).trans (card_biUnion_le ..)
  simp only [hc] at h
  rw [Fintype.card_sum,nsites,Fintype.card_coe]
  exact (Nat.add_le_add_left h 36).trans (total c)

def raw : Cut → ℚ | .chamber => 3009/32 | .layer => 347/10

theorem raw_nonneg (c : Cut) : 0≤raw c := by cases c <;> decide +kernel

theorem matrix (c : Cut) (p : ℕ) [Fact p.Prime] (hp3 : p%4=3) :
    NormLe (matI (starM0 (left c p) (right c p) (pairs c)) (starM1 (sign c p) (pairs c))) (raw c:ℝ) := by
  cases c with
  | chamber =>
    rw [show matI (starM0 (left .chamber p) (right .chamber p) (pairs .chamber)) (starM1 (sign .chamber p) (pairs .chamber)) =
        fun i j => sparseMatrix (physical .chamber).sgn i j from funext fun i => funext fun j => entries .chamber p hp3 i j]
    rw [show (raw .chamber:ℝ)=3009/32 by norm_num [raw]]
    exact sparse_norm _ _ (by norm_num) Root.LL20.sgn_antisymm
      (reindex_test LL20_chart _ _ LL20_physical_sign (3009/32) (fun σ hσ => by
        have ht := LL20.Midpoint.test σ hσ
        rw [show LL20.Midpoint.d=LL20.d from rfl] at ht
        simpa only [Complex.ofReal_pow] using ht))
  | layer => exact matrix_form_bound .layer p hp3

def feature (c : Cut) := 41*count c

theorem synthesis (c : Cut) {p : ℕ} [Fact p.Prime] (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) (h : (Index c) → ZMod p → ℂ)
    (hh : ∀ a, meanC (h a) = 0) :
    ∑ x, ((physical c).halfLaw hne).weight x * ‖∑ a, kerMap (SpectralD.featKer (pairs c) a) (h a) x‖^2 ≤
      (1+(feature c:ℝ)*rp p) * ∑ a, l2sq (h a) := by
  obtain ⟨h0,h1,hinv,hinj⟩ := graphWeight_hyps (physical c).halfGraph ((physical c).half_nonempty hne)
  have hr : 0 ≤ rp p := by unfold rp; positivity
  apply features_synthesis (by omega) hp3 _ h0 h1 hinv hinj (pairs c) (fun S hS => (pair_nonempty c) ⟨S,hS⟩)
    (fun _ _ => 41*rp p) (fun _ _ => by positivity) _ ((entry c) hp hp3 hW hne) h hh
  intro t _
  apply quad_le_rowSum _ (fun _ _ => by positivity) (fun _ _ => rfl)
  intro a
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have ht : (Fintype.card (Index c):ℝ)≤count c := by exact_mod_cast dimension c
  apply (mul_le_mul_of_nonneg_right ht (mul_nonneg (by norm_num : (0:ℝ)≤41) hr)).trans_eq
  unfold feature
  push_cast
  ring

end Sarkozy.RecordInduction.UpperPrime.RootFrame.MidpointFrame
