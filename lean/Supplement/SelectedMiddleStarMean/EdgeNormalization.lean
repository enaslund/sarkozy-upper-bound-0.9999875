module

public import Sarkozy.Variance.WeightedIdentityCertificate.Reductions22
public import Sarkozy.Variance.WeightedIdentityExpansion

/-! A certificate can compare signed products by sorting the two endpoints of each
edge and checking equality of the resulting multisets, including multiplicity. -/
@[expose] public section
namespace Sarkozy.Variance.WeightedIdentityCertificate.FirstMoment

open Sarkozy.L20Cap Sarkozy.Variance.CharacterGraph

def orientedEdge (e : Fin 6 × Fin 6) : Fin 6 × Fin 6 :=
  if e.1 ≤ e.2 then e else (e.2, e.1)

def edgeSign (e : Fin 6 × Fin 6) : ℤ := if e.1 ≤ e.2 then 1 else -1

def orientedEdges (G : Graph) : Multiset (Fin 6 × Fin 6) := G.map orientedEdge

def graphSign (G : Graph) : ℤ := (G.map edgeSign).prod

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

theorem edgeProd_relabel (G : Graph) (e : Fin 6 → Fin 6) (x : Fin 6 → F) :
    edgeProd F (G.map (fun ab => (e ab.1, e ab.2))) x = edgeProd F G (x ∘ e) := by
  induction G with
  | nil => rfl
  | cons ab G ih => simp only [List.map_cons, edgeProd, ih, Function.comp_apply]

theorem edgeProd_oriented (hm1 : quadraticChar F (-1) = -1) (G : Graph) (x : Fin 6 → F) :
    edgeProd F G x = (graphSign G : ℝ) *
      ((orientedEdges G).map (fun ab => chi (x ab.2 - x ab.1))).prod := by
  induction G with
  | nil => simp [edgeProd, graphSign, orientedEdges]
  | cons ab G ih =>
    have h : chi (x ab.2 - x ab.1) = (edgeSign ab : ℝ) *
        chi (x (orientedEdge ab).2 - x (orientedEdge ab).1) := by
      by_cases e : ab.1 ≤ ab.2
      · simp [edgeSign, orientedEdge, e]
      · simp [edgeSign, orientedEdge, e, chi_sub_comm hm1 (x ab.2) (x ab.1)]
    simp only [edgeProd, graphSign, orientedEdges, List.map_cons, List.prod_cons,
      Int.cast_mul, ← Multiset.cons_coe, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [h, ih]
    ring

theorem edgeProd_match (hm1 : quadraticChar F (-1) = -1) (G H : Graph) (s : ℤ)
    (h : orientedEdges G = orientedEdges H) (hs : graphSign G = s * graphSign H)
    (x : Fin 6 → F) : edgeProd F G x = (s : ℝ) * edgeProd F H x := by
  rw [edgeProd_oriented F hm1 G, edgeProd_oriented F hm1 H, h, hs, Int.cast_mul, mul_assoc]

theorem edgeProd_match_pos (hm1 : quadraticChar F (-1) = -1) (G H : Graph)
    (h : orientedEdges G = orientedEdges H) (hs : graphSign G = 1 * graphSign H)
    (x : Fin 6 → F) : edgeProd F G x = 1 * edgeProd F H x := by
  simpa only [Int.cast_one] using edgeProd_match F hm1 G H 1 h hs x

theorem edgeProd_match_neg (hm1 : quadraticChar F (-1) = -1) (G H : Graph)
    (h : orientedEdges G = orientedEdges H) (hs : graphSign G = -1 * graphSign H)
    (x : Fin 6 → F) : edgeProd F G x = -1 * edgeProd F H x := by
  simpa only [Int.cast_neg, Int.cast_one] using edgeProd_match F hm1 G H (-1) h hs x

end Sarkozy.Variance.WeightedIdentityCertificate.FirstMoment
