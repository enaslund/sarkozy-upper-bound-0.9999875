module

public import Supplement.PhysicalUpperSoftNineExpansion
public import Supplement.PhysicalUpperSoftNineFrameGeometry
public import Sarkozy.ExtractionK.TwoSided

/-! The row and column collision counts for the actual occupied signed
coefficients of the nine-label old and softened kernels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK
open Sarkozy.UpperComparison
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def incidence (D : Coeff) (i j : I) : ℤ := if D i j=0 then 0 else 1

def collSum (k : Fin 3) (σ : I → I → ℤ) : ℕ :=
  ∑ i,∑ j, 2^(collisionR σ i - (if j∈rowsN σ i then 1 else 0) + rowsMg (halfGraph k) σ j i)

def collGeometry (k : Fin 3) (D : Coeff) (cap : ℕ) : Prop :=
  (∀ i j, |D i j|≤1) ∧
  ∀ dir : Bool, let s := if dir then skT (incidence D) else incidence D
    (∀ i, degree k i+collisionR s i≤7) ∧ collSum k s≤cap

instance (k : Fin 3) (D : Coeff) (cap : ℕ) : Decidable (collGeometry k D cap) := by
  unfold collGeometry
  infer_instance

def oldCollCap (k : Fin 3) : ℕ := ![633,339,339] k
def newCollCap (k : Fin 3) : ℕ := ![812,819,366] k

theorem old_collision_geometry (k : Fin 3) : collGeometry k (old k) (oldCollCap k) := by
  fin_cases k <;> decide +kernel

theorem new_collision_geometry (k : Fin 3) (φ : Pat (st k)) :
    upperFate (ordinary (st k) φ)=.changed → collGeometry k (new φ) (newCollCap k) := by
  fin_cases k
  · rcases φ with ⟨a,b⟩
    change Fin 3 at a
    change Fin 3 at b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · rcases φ with ⟨a,b⟩
    change Fin 3 at a
    change Fin 2 at b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · rcases φ with ⟨a,b⟩
    change Fin 2 at a
    change Fin 3 at b
    fin_cases a <;> fin_cases b <;> decide +kernel

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem overlap (x y : I → ZMod p) : 1≤collisionCommon x y ↔ ¬∀ i j,x i≠y j := by
  change 0<(univ.image x ∩ univ.image y).card ↔ _
  rw [card_pos]
  simp only [Finset.Nonempty,mem_inter,mem_image,mem_univ,true_and,not_forall,not_not]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,j,h⟩
    exact ⟨i,j,h.symm⟩
  · rintro ⟨i,j,h⟩
    exact ⟨x i,⟨i,rfl⟩,j,h.symm⟩

theorem physical_collision (D : Coeff) (x y : I → ZMod p) :
    collisionPart D x y=skCollKerColl (incidence D) (fun e => (D e.1 e.2:ℝ)) x y := by
  unfold collisionPart skCollKerColl
  by_cases dis : ∀ i j,x i≠y j
  · rw [ite_eq_left dis,ite_eq_right (fun h => (overlap x y).mp h dis)]
  rw [ite_eq_right dis,ite_eq_left ((overlap x y).mpr dis)]
  unfold softKer
  have hsub : collisionCross (incidence D) ⊆ univ := subset_univ _
  calc _ = ∏ e ∈ collisionCross (incidence D),(1+(D e.1 e.2:ℝ)*chiRe (y e.2-x e.1)) := by
             apply (prod_subset hsub ?_).symm
             intro e _ hn
             have hd : D e.1 e.2=0 := by simpa [collisionCross,incidence] using hn
             simp [hd]
       _ = _ := by
             apply prod_congr rfl
             intro e he
             have hd : D e.1 e.2≠0 := by simpa [collisionCross,incidence] using he
             simp [incidence,hd,chiRe]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
