module

public import Supplement.PhysicalUpperSoftNineHalf
public import Sarkozy.SpectralD.GraphPivotCoarse
public import Sarkozy.SpectralD.CollisionOperators
public import Sarkozy.SpectralD.TailCounts
public import Supplement.SelectedUpperFEGeometry

/-! Pivot densities for the physical DD, DS and SD half graphs on nine sites. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.Labellings Sarkozy.Extraction
open scoped BigOperators symmDiff

def degree (k : Fin 3) (i : I) := rowsDeg0 (halfGraph k) i

theorem degree_le : ∀ k i,degree k i ≤ 3 := by decide +kernel

/-- An isolated pivot has the tightest conditional density. Use the first
such vertex if there is one, and otherwise the first vertex in the difference. -/
def pivot (k : Fin 3) (D : Finset I) : I :=
  let isolated := D.filter fun j => degree k j=0
  if h : isolated.Nonempty then isolated.min' h else if h : D.Nonempty then D.min' h else 0

theorem pivot_mem (k : Fin 3) (D : Finset I) (h : D.Nonempty) : pivot k D∈D := by
  unfold pivot
  dsimp only
  split_ifs with hz
  · exact (mem_filter.mp (min'_mem _ hz)).1
  · exact min'_mem _ h

noncomputable def density (k : Fin 3) (i : I) : ℝ := (2:ℝ)^(degree k i)*(1000001/1000000)

variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

theorem pivot_density (hp : 2^47 ≤ p) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (i : I) (x : I → ZMod p) (t : ZMod p)
    (hx : (halfLaw hn).weight x ≠ 0) : condLaw (halfLaw hn).weight i x t ≤ density k i / p := by
  have he : TraceMixing.coarseErr p (degree k i) 9 ≤ 1/1250000 := by
    rw [←coarseError_eq_coarseErr (Nat.cast_nonneg p)]
    apply (coarseError_mono (by norm_num) (degree_le k i)).trans
    rw [coarseError_eq]
    have hr := UpperPrime.FE.rate (show 2^46≤p by omega)
    have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) hr 2
    norm_num at hr h2 ⊢
    linarith
  have hd : nbrCount (halfGraph k) (univ.erase i) i = degree k i :=
    (rowsDeg0_eq_full_nbrCount _ _).symm
  have hcard : Fintype.card I=9 := Fintype.card_fin 9
  have h := graphWeight_condLaw_le_coarse w (halfGraph k) (chart_nonempty hn) i (by rw [hd,hcard]; linarith) x t hx
  rw [hd,hcard] at h
  apply h.trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  rw [div_le_iff₀ (by linarith)]
  have h1 : (1:ℝ) ≤ (1000001/1000000)*(1-TraceMixing.coarseErr p (degree k i) 9) := by linarith
  simpa only [density,mul_assoc,mul_one] using mul_le_mul_of_nonneg_left h1 (show 0≤(2:ℝ)^(degree k i) by positivity)

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
