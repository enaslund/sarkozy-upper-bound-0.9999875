module

public import Sarkozy.F3Kernel.GraphWeights

/-! Sharp upper bounds for the special-value sums at all historical insertion degrees. -/

@[expose] public section

namespace Sarkozy.Supplement.AnchorPrice

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.F3Kernel
open Sarkozy.F3Kernel.GraphData

inductive Cut | ll20 | ll22 deriving DecidableEq, Repr

def Cut.withinHalf : Cut → Fin 36 → Fin 36 → Bool
  | .ll20 => internal20 | .ll22 => internal22

def Cut.cross : Cut → Fin 36 → Fin 36 → Bool
  | .ll20 => cross20 | .ll22 => cross22

noncomputable def Cut.graph : Cut → OrientedGraph (Fin 36)
  | .ll20 => graph20 | .ll22 => graph22

noncomputable def Cut.sign : Cut → Fin 36 → Fin 36 → ℤ
  | .ll20 => sign20 | .ll22 => sign22

theorem Cut.withinHalf_eq (c : Cut) (i j : Fin 36) :
    c.withinHalf i j = true ↔ graphAdj c.graph i j := by
  cases c
  exacts [internal20_eq i j, internal22_eq i j]

theorem Cut.cross_eq (c : Cut) (i j : Fin 36) :
    c.cross i j = true ↔ c.sign i j ≠ 0 := by
  cases c
  exacts [cross20_eq i j, cross22_eq i j]

theorem Cut.degree (c : Cut) : univ.sup (rowsDeg0 c.graph) ≤ 10 := by
  cases c
  exacts [degree20_sup, degree22_sup]

def natWeight (c : Cut) (cover : Bool) : Fin 36 → Fin 36 → ℕ :=
  if cover then finiteRho c.withinHalf c.cross else finiteM c.withinHalf c.cross

noncomputable def realWeight (c : Cut) (cover : Bool) : Fin 36 → Fin 36 → ℝ :=
  if cover then weightRho c.graph c.sign else weightM c.graph c.sign

theorem natWeight_cast (c : Cut) (cover : Bool) (i j : Fin 36) :
    (natWeight c cover i j : ℝ) = realWeight c cover i j := by
  cases cover
  exacts [finiteM_cast _ _ c.withinHalf_eq c.cross_eq i j,
    finiteRho_cast _ _ c.withinHalf_eq c.cross_eq i j]

/-- Doubled maxima; rows can have half-integral prices. -/
def twiceMaximum (c : Cut) (cover : Bool) (s : ℕ) : ℕ :=
  match c, cover with
  | .ll20, false => 1620 - (s-10) - 3*(s-12) - 12*(s-18)
  | .ll20, true => 268224 - 4*(s-8) - 60*(s-16)
  | .ll22, false => 3056 - 2*(s-10) - 6*(s-18)
  | .ll22, true => 2234112 - 4*(s-10) - 60*(s-18)

/-- At a threshold b, the loss is the sum of (b-w)₊ over all cross-neighbors. For
any h chosen neighbors, the sum of their weights is at least hb minus this loss. -/
private structure Profile where
  degree : ℕ
  total : ℕ
  threshold : Fin 3 → ℕ
  loss : Fin 3 → ℕ

private def profile (c : Cut) (cover : Bool) (i : Fin 36) : Profile :=
  match c, cover with
  | .ll20, false =>
    if 12 ≤ codes20.getD i 0 ∧ codes20.getD i 0 < 24 then ⟨8, 732, ![1,4,4], ![0,24,24]⟩
    else ⟨10,810, ![1,4,16], ![0,6,102]⟩
  | .ll20, true =>
    if 12 ≤ codes20.getD i 0 ∧ codes20.getD i 0 < 24 then ⟨8,134112, ![4,64,64], ![0,480,480]⟩
    else ⟨10,134016, ![4,64,64], ![0,480,480]⟩
  | .ll22, false => ⟨10,1528, ![2,8,8], ![0,48,48]⟩
  | .ll22, true => ⟨10,1117056, ![4,64,64], ![0,480,480]⟩

private def physicalProfile (c : Cut) (cover : Bool) (i : Fin 36) : Prop :=
  let p := profile c cover i;
  (univ.filter (fun j => c.withinHalf i j = true)).card = p.degree ∧
  (∑ j, natWeight c cover i j) = p.total ∧
  ∀ z : Fin 3, (∑ j ∈ univ.filter (fun j => c.cross j i = true),
    (p.threshold z - natWeight c cover i j)) = p.loss z

private instance (c : Cut) (cover : Bool) (i : Fin 36) : Decidable (physicalProfile c cover i) := by
  unfold physicalProfile
  dsimp only
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem profiles (c : Cut) (cover : Bool) : ∀ i, physicalProfile c cover i := by
  cases c <;> cases cover <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem thresholds (c : Cut) (cover : Bool) : ∀ (i : Fin 36) (s : Fin 21),
    ∃ z, 2*(profile c cover i).total + (profile c cover i).loss z ≤
      twiceMaximum c cover s + (s.val - (profile c cover i).degree)*(profile c cover i).threshold z := by
  cases c <;> cases cover <;> decide +kernel

/-- The threshold inequality works for any h-subset, hence also for the minimum in leafSigma. -/
private theorem forced_sum (N H : Finset (Fin 36)) (hH : H ⊆ N) (w : Fin 36 → ℕ) (b : ℕ) :
    H.card * b ≤ ∑ j ∈ H, w j + ∑ j ∈ N, (b - w j) := by
  calc
    H.card * b = ∑ _ ∈ H, b := by simp
    _ ≤ ∑ j ∈ H, (w j + (b - w j)) := sum_le_sum (fun j _ => by omega)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact Nat.add_le_add_left (sum_le_sum_of_subset hH) _

theorem special_sum_le (c : Cut) (cover : Bool) (s : Fin 21) :
    leafS c.graph c.sign (realWeight c cover) s ≤ (twiceMaximum c cover s : ℝ) / 2 := by
  unfold leafS
  split_ifs with hn
  · apply sup'_le
    intro i hi
    let p := profile c cover i
    obtain ⟨hdeg, htotal, hloss⟩ := profiles c cover i
    have hdeg' : rowsDeg0 c.graph i = p.degree := by
      simpa only [rowsDeg0, rowsAdj, c.withinHalf_eq, graphAdj, or_comm] using hdeg
    let h := leafH0 c.graph i s
    have hval : h = s.val - p.degree := by simp only [h, leafH0, hdeg']
    have hex : h ≤ (rowsN c.sign i).card := by
      have hsd := (mem_filter.mp hi).2
      unfold leafD leafR at hsd
      dsimp [h, leafH0]
      omega
    obtain ⟨z, hz⟩ := thresholds c cover i s
    let N := univ.filter (fun j => c.cross j i = true)
    have hN : N = rowsN c.sign i := by simp only [N, rowsN, c.cross_eq]
    have hs : ((h * p.threshold z : ℕ) : ℝ) - p.loss z ≤
        leafSigma c.sign (realWeight c cover) i h := by
      rw [leafSigma, dite_eq_left (powersetCard_nonempty.mpr hex)]
      apply le_inf'
      intro H hH
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hH
      have hh := forced_sum N H (hN ▸ hsub) (natWeight c cover i) (p.threshold z)
      rw [hcard, show (∑ j ∈ N, (p.threshold z - natWeight c cover i j)) = p.loss z from hloss z] at hh
      have cast : ((h * p.threshold z : ℕ) : ℝ) ≤
          ((∑ j ∈ H, natWeight c cover i j : ℕ) : ℝ) + p.loss z := by exact_mod_cast hh
      simpa only [Nat.cast_sum, natWeight_cast, sub_le_iff_le_add] using (sub_le_iff_le_add.mpr cast)
    have ht : ∑ j, realWeight c cover i j = (p.total : ℝ) := by
      simpa only [← natWeight_cast, ← Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) htotal
    have hz' : 2*(p.total : ℝ) + p.loss z ≤ (twiceMaximum c cover s : ℝ) +
        ((h * p.threshold z : ℕ) : ℝ) := by exact_mod_cast (hval ▸ hz)
    rw [ht]
    change _ - leafSigma _ _ _ h / 2 ≤ _
    linarith
  · positivity

end Sarkozy.Supplement.AnchorPrice
