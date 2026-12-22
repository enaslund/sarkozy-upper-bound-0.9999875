module

public import Supplement.PhysicalUpperLineDenseNorm
public import Supplement.PhysicalUpperLineDenseTables

/-! Lift finite certificates for the singleton block and higher-star Gram
to the norm of the complex coefficient matrix of the physical mixture. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Matrix Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Nine.Soft
open scoped ComplexOrder

private theorem table_eq {n : ℕ} (A : PSD.Table n) (f : Fin n → Fin n → ℚ)
    (h : ∀ i j, PSD.entry A i j = f i j) :
    A = Vector.ofFn fun i => Vector.ofFn fun j => f i j := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn]
  exact h ⟨i,hi⟩ ⟨j,hj⟩

/-- The stored signs include both Hermitian gates on arbitrary complex vectors. -/
theorem norm_of_tables (v : Fin 3) (vis sk : Bool)
    (G Δ : PSD.Table (width vis))
    (hG : ∀ i j, PSD.entry G i j = gram (cached v vis) sk i j)
    (hΔ : ∀ i j, PSD.entry Δ i j = (cached v vis).delta i j)
    (h : ∀ sign x, 0 ≤ PSD.form (schurTable G Δ (cap v vis sk) sk sign) x) :
    NormLe (fun i j => full (data v vis) sk i j) (cap v vis sk : ℝ) := by
  rw [←cached_eq]
  have pos : ∀ (a : Fin 3) (b c : Bool), 0 < cap a b c := by decide +kernel
  apply norm_from_positive _ _ _ (pos v vis sk)
  intro sign
  let D := cached v vis
  let k := cap v vis sk
  have herm := test_hermitian D k sk sign
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨herm,fun z => Complex.nonneg_iff.mpr ⟨?_,(herm.im_star_dotProduct_mulVec_self z).symm⟩⟩
  rw [←PSD.realify_form _ _ (test_entries D k sk sign) z]
  unfold realTest
  rw [←table_eq G _ hG,←table_eq Δ _ hΔ]
  exact h sign _

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
