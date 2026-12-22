module

public import Supplement.PhysicalUpperStrictOld

/-! The scalar gates of the six-query SS comparison, at every prime above
the finite upper threshold. Remainders and correction prices are divided by
their stated powers of the reciprocal square root. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict.Prices

noncomputable def remainderRate (r : ℝ) := 102/(1-8*r^2)^2+192
noncomputable def mass (r : ℝ) := 1-(6+remainderRate r)*r^2
noncomputable def leading (r : ℝ) := (1+88*r)*(1+√2)
noncomputable def fullRate (r : ℝ) := (leading r+remainderRate r*r)/mass r
noncomputable def ratio (r : ℝ) := 1+13*r^2
noncomputable def contraction (r : ℝ) := ratio r*(fullRate r*r+(13*r^2)^2)
noncomputable def potentialRate (r : ℝ) :=
  13+(8*ratio r/√(mass r))*13/(1-contraction r)
noncomputable def correctionRate (r : ℝ) := 2*potentialRate r*(fullRate r+13*r)*r^2
noncomputable def skew (r : ℝ) := (leading r/2+remainderRate r*r)/mass r+correctionRate r
noncomputable def old (r : ℝ) := 81*r/(1-89*r^2)

/-- Positive normalizers, contraction, positivity of the additive repair,
both recorded prices, and the two full norms on non-singleton prime supports. -/
theorem gates_with_norms {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1/11860000) :
    0 < mass r ∧ contraction r < 1/2 ∧ 2*potentialRate r*r^2 < 1 ∧
    skew r ≤ 1.208 ∧ skew r+old r ≤ 1.208 ∧
    ((fullRate r+correctionRate r)^2+(old r)^2)*r ≤ 1.208 ∧ fullRate r+correctionRate r ≤ 3 ∧ old r ≤ 1 := by
  have hq : r^2 ≤ (1/11860000:ℝ)^2 := by gcongr
  have hx : (999999/1000000:ℝ) ≤ 1-8*r^2 := by linarith
  have hrem : remainderRate r ≤ 295 := by
    unfold remainderRate
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 999999/1000000) hx 2
    rw [div_add',div_le_iff₀ (sq_pos_of_pos (by linarith : 0<1-8*r^2))] <;> nlinarith
  have rem₀ : 0 ≤ remainderRate r := by unfold remainderRate; positivity
  have hm : (999999/1000000:ℝ) ≤ mass r := by
    unfold mass
    linarith [mul_le_mul_of_nonneg_right (add_le_add_left hrem 6) (sq_nonneg r)]
  have m₀ : 0 < mass r := by linarith
  have sqrt₂ : √(2:ℝ) ≤ 1.414214 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have hl : leading r ≤ 2.41424 := by
    unfold leading
    nlinarith [mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤88)) 1)
      (add_le_add_left sqrt₂ 1) (by positivity) (by norm_num)]
  have ll : 0 ≤ leading r := by unfold leading; positivity
  have hrm := mul_le_mul hrem ht hr (by norm_num)
  have hc : fullRate r ≤ 2.415 := by unfold fullRate; rw [div_le_iff₀ m₀]; linarith
  have c₀ : 0 ≤ fullRate r := by unfold fullRate; positivity
  have ha : ratio r ≤ 1.000001 := by unfold ratio; linarith
  have a₀ : 0 ≤ ratio r := by unfold ratio; positivity
  have hqr : 13*r^2 ≤ 0.000001 := by linarith
  have hρ : contraction r ≤ 0.000001 := by
    unfold contraction
    have hu := add_le_add (mul_le_mul hc ht hr (by norm_num)) (pow_le_pow_left₀ (by positivity) hqr 2)
    linarith only [mul_le_mul ha hu (by positivity) (by norm_num)]
  have hden : (999999/1000000:ℝ) ≤ √(mass r) := (Real.le_sqrt (by norm_num) m₀.le).mpr (by linarith)
  have hden₀ : 0 < √(mass r) := Real.sqrt_pos.mpr m₀
  have hrat : 8*ratio r/√(mass r) ≤ 8.001 := (div_le_iff₀ hden₀).mpr (by linarith)
  have hP : potentialRate r ≤ 118 := by
    unfold potentialRate
    have hs : 0 < 1-contraction r := by linarith
    have h : (8*ratio r/√(mass r))*13/(1-contraction r) ≤ 105 := (div_le_iff₀ hs).mpr (by linarith)
    linarith only [h]
  have P₀ : 0 ≤ potentialRate r := by
    unfold potentialRate
    have : 0 ≤ 1-contraction r := by linarith
    positivity
  have hfix : correctionRate r ≤ 0.000001 := by
    have h := mul_le_mul (show 2*potentialRate r ≤ 236 by linarith) (show fullRate r+13*r ≤ 2.416 by linarith)
      (by positivity) (by norm_num)
    unfold correctionRate
    linarith only [mul_le_mul h hq (sq_nonneg _) (by norm_num)]
  have fx₀ : 0 ≤ correctionRate r := by unfold correctionRate; positivity
  have hsk : skew r ≤ 1.2072 := by
    unfold skew
    have h : (leading r/2+remainderRate r*r)/mass r ≤ 1.20719 := (div_le_iff₀ m₀).mpr (by linarith)
    linarith only [h,hfix]
  have dold : 0 < 1-89*r^2 := by linarith
  have ho : old r ≤ 0.00001 := by unfold old; rw [div_le_iff₀ dold]; linarith
  have old₀ : 0 ≤ old r := by unfold old; positivity
  refine ⟨m₀,by linarith,by nlinarith only [mul_le_mul_of_nonneg_right hP (sq_nonneg r),hq],by linarith,by linarith,?_,by linarith,by linarith⟩
  have hfull := pow_le_pow_left₀ (add_nonneg c₀ fx₀) (add_le_add hc hfix) 2
  have hs := add_le_add hfull (pow_le_pow_left₀ old₀ ho 2)
  linarith only [mul_le_mul hs ht hr (by norm_num)]

theorem gates {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1/11860000) :
    0 < mass r ∧ contraction r < 1/2 ∧ 2*potentialRate r*r^2 < 1 ∧
    skew r ≤ 1.208 ∧ skew r+old r ≤ 1.208 ∧
    ((fullRate r+correctionRate r)^2+(old r)^2)*r ≤ 1.208 := by
  obtain ⟨a,b,c,d,e,f,_,_⟩ := gates_with_norms hr ht
  exact ⟨a,b,c,d,e,f⟩

theorem physical_radius (p : ℕ) (hp : 2^47 ≤ p) : (√(p:ℝ))⁻¹ ≤ 1/11860000 := by
  have h : (11860000:ℝ) ≤ √(p:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by exact_mod_cast (by omega : 11860000^2 ≤ p))
  rw [one_div]
  exact inv_anti₀ (by norm_num) h

theorem physical_gates (p : ℕ) (hp : 2^47 ≤ p) :
    let r := (√(p:ℝ))⁻¹
    0 < mass r ∧ contraction r < 1/2 ∧ 2*potentialRate r*r^2 < 1 ∧
    skew r ≤ 1.208 ∧ skew r+old r ≤ 1.208 ∧
    ((fullRate r+correctionRate r)^2+(old r)^2)*r ≤ 1.208 := by
  exact gates (by positivity) (physical_radius p hp)

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict.Prices
