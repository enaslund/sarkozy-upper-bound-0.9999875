module

public import Supplement.SelectedMiddleL20Chart
public import Sarkozy.Variance.RootCountAssembly

/-! The actual chamber completion count, split into the new pair in the even
component and the four free labels of the odd component (Section 22). -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Completions
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def ends (b : PairT F) : Fin 2 → F := ![b.val.1,b.val.2]
def good (C : CoreT F) (b : PairT F) : Prop := Accepts b.val.1 C.val ∧ Accepts b.val.2 C.val

noncomputable local instance (C : CoreT F) (b : PairT F) : Decidable (good C b) := Classical.propDecidable _

noncomputable def odd (b : PairT F) : Finset (CoreT F) := by
  classical exact univ.filter (fun C => good C b)

noncomputable def even (x : CoreT F×PairT F) : Finset (PairT F) := by
  classical exact univ.filter fun e => good x.1 e ∧ ∀ i j,ends x.2 i≠ends e j

/-- The six forbidden even labels are the four old core labels and the two new
labels. Taking the union accounts for overlaps without an extra assumption. -/
def forbidden (x : CoreT F×PairT F) (e : PairT F) : Finset F :=
  univ.image x.1.val ∪ univ.image (ends e)

noncomputable def available (x : CoreT F×PairT F) (e : PairT F) : Finset (CoreT F) := by
  classical exact (odd x.2).filter fun C => ∀ i,C.val i∉forbidden x e

noncomputable def count (x : CoreT F×PairT F) : ℕ := ∑ e∈even x,(available x e).card

private theorem rk (hm : quadraticChar F (-1)= -1) (C : CoreT F) (b : PairT F) :
    Rk C b=if good C b then 256 else 0 := by
  classical
  rw [Rk,Kz_eq_ite hm C.property,Kz_eq_ite hm C.property]
  unfold good
  split_ifs <;> simp_all
  norm_num

private theorem separated (hm : quadraticChar F (-1)= -1) {C : CoreT F} {b : PairT F}
    (hg : good C b) (k : Fin 4) (i : Fin 2) : C.val k≠ends b i := by
  classical
  have hk := Kz_core hm C.property k
  have hi : Accepts (ends b i) C.val := by fin_cases i <;> first | exact hg.1 | exact hg.2
  intro he; rw [he,Kz_eq_ite hm C.property,ite_eq_left hi] at hk; norm_num at hk

private def posCore : Fin 4→Fin 6 := ![0,1,4,5]
private def posPair : Fin 2→Fin 6 := ![2,3]
private theorem core_label (x : CoreT F×PairT F) (i : Fin 4) : labels x (posCore i)=x.1.val i := by
  fin_cases i <;> rfl
private theorem pair_label (x : CoreT F×PairT F) (i : Fin 2) : labels x (posPair i)=ends x.2 i := by
  fin_cases i <;> rfl
private theorem covered : ∀ j : Fin 6,(∃ i,posCore i=j)∨(∃ i,posPair i=j) := by decide +kernel

private theorem valid (hm : quadraticChar F (-1)= -1) (x : CoreT F×PairT F) (C : CoreT F) (e : PairT F) :
    (Avoid (C,e) ∧ Disj x (C,e) ∧ good x.1 e ∧ good C x.2) ↔ e∈even x ∧ C∈available x e := by
  classical
  simp only [even,available,odd,mem_filter,mem_univ,true_and,forbidden,mem_union,mem_image,
    not_or,not_exists]
  constructor
  · rintro ⟨⟨h0,h1⟩,hd,he,hc⟩
    refine ⟨⟨he,fun i j => ?_⟩,hc,fun i => ⟨fun j => ?_,fun j => ?_⟩⟩
    · exact (pair_label x i ▸ pair_label (C,e) j ▸ hd (posPair i) (posPair j))
    · simpa only [core_label] using hd (posCore j) (posCore i)
    · fin_cases j <;> first | exact h0 i | exact h1 i
  · rintro ⟨⟨he,hbb⟩,hc,hn⟩
    refine ⟨⟨fun i => (hn i).2 0,fun i => (hn i).2 1⟩,?_,he,hc⟩
    intro i j
    rcases covered i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases covered j with ⟨j,rfl⟩|⟨j,rfl⟩
    · simpa only [core_label] using (hn j).1 i
    · simpa only [core_label,pair_label] using separated hm he i j
    · simpa only [core_label,pair_label] using (separated hm hc j i).symm
    · simpa only [pair_label] using hbb i j

theorem raw_entry (hm : quadraticChar F (-1)= -1) (x : CoreT F×PairT F) (C : CoreT F) (e : PairT F) :
    (if Avoid (C,e) then K0 x (C,e) else 0)=if e∈even x ∧ C∈available x e then 2^16 else 0 := by
  classical
  simp only [←valid hm,K0,Ksoft,rk hm]
  by_cases ha : Avoid (C,e) <;> by_cases hd : Disj x (C,e) <;> by_cases he : good x.1 e <;>
    by_cases hc : good C x.2 <;> norm_num [ha,hd,he,hc]

theorem raw_total (hm : quadraticChar F (-1)= -1) (x : CoreT F×PairT F) :
    ∑ y : CoreT F×PairT F,(if Avoid y then K0 x y else 0)=(2:ℝ)^16*count x := by
  classical
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [raw_entry hm]
  unfold count
  push_cast
  rw [mul_sum,←sum_ite_mem_eq (even x) (fun e => (2:ℝ)^16*(available x e).card)]
  apply sum_congr rfl; intro e _
  by_cases h : e∈even x
  · simp only [h,true_and,↓reduceIte,sum_ite_mem_eq,sum_const,nsmul_eq_mul]
    ring
  · simp [h]

/-- The number of odd completions before excluding even labels is independent
of the ordered old pair, including the two different classes of differences. -/
theorem odd_card (hm : quadraticChar F (-1)= -1) [Nonempty (CoreT F)] [Nonempty (PairT F)]
    (b b' : PairT F) : (odd b).card=(odd b').card := by
  classical
  have adj (a : PairT F) : recAdj (coreLaw (F:=F)) Rk (fun _ => 1) a =
      256*((odd a).card:ℝ)/Fintype.card (CoreT F) := by
    rw [recAdj,coreLaw,FiniteLaw.expect_uniform]; congr 1
    simp only [mul_one,rk hm,odd,Finset.sum_ite,Finset.sum_const_zero,add_zero,
      Finset.sum_const,nsmul_eq_mul]; ring
  have e := adj_const hm (φ:=fun _ => (1:ℝ)) (fun _ _ _ _ => rfl) b b'
  rw [adj,adj] at e
  have hc : (Fintype.card (CoreT F):ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he := (div_left_inj' hc).mp e
  exact_mod_cast (show ((odd b).card:ℝ)=(odd b').card by linarith only [he])

end Sarkozy.RecordInduction.MiddleRoot.L20.Completions
