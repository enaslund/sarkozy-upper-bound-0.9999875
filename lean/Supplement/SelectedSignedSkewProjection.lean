module

public import Supplement.SelectedSignedSymmetric

/-! The skew difference of a kernel carrying the middle-coordinate means into
their orthogonal complement has the same norm bound as the one-way kernel. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Skew

open Finset Sarkozy.SignedEstimates
variable {F : Type} [Field F] [Fintype F]
local notation "pF" => (Fintype.card F : ℝ)
local notation "T" => Fin 3 → F

noncomputable def avg (f : T → ℝ) (x : T) := (∑ z, f ![x 0,z,x 2])/pF
noncomputable def rest (f : T → ℝ) (x : T) := f x-avg f x
noncomputable def form (K : T → T → ℝ) (f g : T → ℝ) := ∑ x, ∑ y, f x*K x y*g y
noncomputable def size (f : T → ℝ) := √(∑ x, f x^2)

omit [Field F] in
private theorem over_middle (f : T → ℝ) : ∑ x, f x = ∑ a, ∑ b, ∑ z, f ![a,z,b] := by
  rw [←Equiv.sum_comp (tri (F := F)),Fintype.sum_prod_type]
  apply sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]
  rfl

private theorem sum_rest (f : T → ℝ) (a b : F) : ∑ z, rest f ![a,z,b] = 0 := by
  have hp : pF ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [rest,avg,Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

omit [Field F] in
theorem size_sq (f : T → ℝ) : size f^2 = ∑ x, f x^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem pythagoras (f : T → ℝ) : size (avg f)^2+size (rest f)^2=size f^2 := by
  have orth : ∑ x, avg f x*rest f x = 0 := by
    rw [over_middle]
    apply sum_eq_zero; intro a _
    apply sum_eq_zero; intro b _
    change (∑ z, ((∑ v, f ![a,v,b])/pF)*rest f ![a,z,b]) = 0
    rw [←mul_sum,sum_rest,mul_zero]
  simp only [size_sq]
  calc _ = (∑ x, f x^2) - 2*∑ x, avg f x*rest f x := by
         rw [←sum_add_distrib,mul_sum,←sum_sub_distrib]
         apply sum_congr rfl; intro x _
         unfold rest
         ring
       _ = _ := by rw [orth,mul_zero,sub_zero]

private theorem projection (K : T → T → ℝ)
    (input : ∀ x a b z, K x ![a,z,b] = K x ![a,0,b])
    (output : ∀ a b y, ∑ z, K ![a,z,b] y = 0) (f g : T → ℝ) :
    form K f g = form K (rest f) (avg g) := by
  have hi (x : T) : (∑ y, K x y*rest g y) = 0 := by
    rw [over_middle]
    apply sum_eq_zero; intro a _
    apply sum_eq_zero; intro b _
    simp only [input x a b,←mul_sum,sum_rest,mul_zero]
  have ho (y : T) : (∑ x, avg f x*K x y) = 0 := by
    rw [over_middle]
    apply sum_eq_zero; intro a _
    apply sum_eq_zero; intro b _
    change (∑ z, ((∑ v, f ![a,v,b])/pF)*K ![a,z,b] y) = 0
    rw [←mul_sum,output,mul_zero]
  have h1 : form K f (rest g) = 0 := by
    unfold form
    apply sum_eq_zero; intro x _
    simp only [mul_assoc,←mul_sum,hi,mul_zero]
  have h2 : form K (avg f) (avg g) = 0 := by
    unfold form
    rw [sum_comm]
    apply sum_eq_zero; intro y _
    rw [←sum_mul,ho,zero_mul]
  calc form K f g = form K f (rest g) + form K (avg f) (avg g) + form K (rest f) (avg g) := by
         unfold form
         simp only [←sum_add_distrib]
         apply sum_congr rfl; intro x _
         apply sum_congr rfl; intro y _
         unfold rest
         ring
       _ = _ := by rw [h1,h2,zero_add,zero_add]

theorem skew_one_way (K : T → T → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (input : ∀ x a b z, K x ![a,z,b] = K x ![a,0,b])
    (output : ∀ a b y, ∑ z, K ![a,z,b] y = 0)
    (bound : ∀ f g, |form K f g| ≤ C*(size f*size g)) (f g : T → ℝ) :
    |form (fun x y => K x y-K y x) f g| ≤ C*(size f*size g) := by
  have split : form (fun x y => K x y-K y x) f g = form K f g-form K g f := by
    unfold form
    conv_rhs => rhs; rw [sum_comm]
    simp only [←sum_sub_distrib]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    ring
  have size0 (u : T → ℝ) : 0 ≤ size u := Real.sqrt_nonneg _
  have hs : size (rest f)*size (avg g)+size (rest g)*size (avg f) ≤ size f*size g := by
    apply (sq_le_sq₀ (add_nonneg (mul_nonneg (size0 _) (size0 _)) (mul_nonneg (size0 _) (size0 _)))
      (mul_nonneg (size0 _) (size0 _))).mp
    calc _ ≤ (size (avg f)^2+size (rest f)^2)*(size (avg g)^2+size (rest g)^2) := by
           nlinarith only [sq_nonneg (size (rest f)*size (rest g)-size (avg f)*size (avg g))]
         _ = _ := by rw [pythagoras,pythagoras,mul_pow]
  rw [split,projection K input output f g,projection K input output g f]
  exact (abs_sub _ _).trans ((add_le_add (bound _ _) (bound _ _)).trans
    (by rw [←mul_add]; exact mul_le_mul_of_nonneg_left hs hc))

end Sarkozy.RecordInduction.VerifiedFold.Skew
