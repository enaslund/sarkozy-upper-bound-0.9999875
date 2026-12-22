module

public import Sarkozy.F3Kernel.RecordAssignments
public import Sarkozy.UpperCapsPaper.HistoricalGraphPrices

/-!
# Historical signatures recovered from packed extraction records

The signature list records the insertion degree of each non-witness vertex and whether
it belongs to the cover. Its entries and the witness exponent are computed from the
cylinder and the two recorded vertex orders. The product identity below interprets
those signatures in the graph coordinates used by the physical leaf estimate.
-/

@[expose] public section

namespace Sarkozy.Supplement.PartitionData

open Sarkozy.F3Kernel Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK

abbrev FactorIndex := Bool × ℕ

structure Profile where
  exponent : ℕ
  indices : List FactorIndex
  deriving DecidableEq

def integratedIndices (G : Consts) : ℕ → ℕ → ℕ → List FactorIndex
  | 0, _, _ => []
  | n + 1, r, T =>
    (false, signature T (firstVertex r)) ::
      integratedIndices G n (Nat.shiftRight r 6) (T + adj64 G (firstVertex r))

noncomputable def sideIndices (G : Consts) (C wl k hw : ℕ) : ℕ → ℕ → ℕ → List FactorIndex
  | 0, _, _ => []
  | n + 1, r, T =>
    if bit C (firstVertex r) then
      (true, signature T (firstVertex r)) ::
        sideIndices G C wl k hw n (Nat.shiftRight r 6) (T + adj64 G (firstVertex r))
    else integratedIndices G (n + 1) r (witSwitch G k wl hw T).2

def evalIndex (m rho : ℕ → ℝ) (i : FactorIndex) : ℝ := if i.1 then rho i.2 else m i.2

private theorem integrated_product (G : Consts) (m rho : ℕ → ℝ) (n r T : ℕ) :
    ((integratedIndices G n r T).map (evalIndex m rho)).prod = integratedProd G m n r T := by
  induction n generalizing r T with
  | zero => rfl
  | succ n ih => simp only [integratedIndices, List.map_cons, List.prod_cons, ih, integratedProd]; rfl

private theorem side_product (G : Consts) (m rho : ℕ → ℝ) (C wl k hw n r T : ℕ) :
    ((sideIndices G C wl k hw n r T).map (evalIndex m rho)).prod =
      sideProd G m rho C wl k hw n r T := by
  induction n generalizing r T with
  | zero => rfl
  | succ n ih =>
    simp only [sideIndices, sideProd]
    split
    · simp only [List.map_cons, List.prod_cons, ih]; rfl
    · exact integrated_product _ _ _ _ _ _

private theorem integrated_length (G : Consts) (n r T : ℕ) :
    (integratedIndices G n r T).length = n := by
  induction n generalizing r T with
  | zero => rfl
  | succ n ih => simp only [integratedIndices, List.length_cons, ih]

private theorem side_length (G : Consts) (C wl k hw n r T : ℕ) :
    (sideIndices G C wl k hw n r T).length = n := by
  induction n generalizing r T with
  | zero => rfl
  | succ n ih =>
    simp only [sideIndices]
    split
    · simp only [List.length_cons, ih]
    · exact integrated_length _ _ _ _

def restOfOrder (n r : ℕ) : ℕ := Nat.shiftRight r (6*n)

private theorem restOfOrder_step (n r : ℕ) :
    restOfOrder n (Nat.shiftRight r 6) = restOfOrder (n+1) r := by
  change (r >>> 6) >>> (6*n) = r >>> (6*(n+1))
  rw [← Nat.shiftRight_add]
  congr 1
  omega

private theorem uLoop_rest {G : Consts} {n r mask T acc rest out : ℕ}
    (h : uLoop G n r mask T acc = some (rest, out)) : rest = restOfOrder n r := by
  induction n generalizing r mask T acc with
  | zero =>
    change (bif Nat.beq mask FULL64 then some (r, acc) else none) = some (rest, out) at h
    simp only [Bool.cond_eq_ite] at h
    split at h <;> cases h
    simp [restOfOrder]
  | succ n ih =>
    rw [uLoop_succ] at h
    simp only [Bool.cond_eq_ite] at h
    split at h
    · cases h
    · split at h
      · exact (ih h).trans (restOfOrder_step _ _)
      · cases h

private theorem cLoop_rest {G : Consts} {FTr C wl k hw n r mask T acc rest ex out : ℕ}
    (h : cLoop G FTr C wl k hw n r mask T acc = some (rest, ex, out)) :
    rest = restOfOrder n r := by
  induction n generalizing r mask T acc with
  | zero =>
    change (bif Nat.beq mask FULL64 then some (r, (witSwitch G k wl hw T).1, acc)
      else none) = some (rest, ex, out) at h
    simp only [Bool.cond_eq_ite] at h
    split at h <;> cases h
    simp [restOfOrder]
  | succ n ih =>
    rw [cLoop_succ] at h
    simp only [Bool.cond_eq_ite] at h
    split at h
    · split at h
      · cases h
      · split at h
        · exact (ih h).trans (restOfOrder_step _ _)
        · cases h
    · split at h
      · split at h
        · cases h
        next _ _ hu => cases h; exact uLoop_rest hu
      · cases h

noncomputable def sideExponent (G : Consts) (C wl k hw n r T : ℕ) : ℕ :=
  (witSwitch G k wl hw (T + ((coverScan C (packedList n r)).map (adj64 G)).sum)).1

/-- A successful packed leaf check determines every input of the historical parity sum. -/
noncomputable def decodeProfile (G : Consts) (c : Cyl) (rec k : ℕ) : Option Profile := do
  let xs := Record.xs rec
  let ys := Record.ys rec
  let V ← vmask k xs 0
  let W ← vmask k ys 0
  let pat ← rectPat (Nat.land (rectangleMask G V W) c.pm) xs ys k (k * k) 0
  let hx := hSum (freeRows G c) k xs
  let hz := hSum (freeCols G c) k ys
  let rest := restOfOrder (36-k) (Record.order rec)
  let eX := sideExponent G (Record.cx rec) xs k hx (36-k) (Record.order rec) (freeRows G c)
  let eZ := sideExponent G (Record.cy rec) ys k hz (36-k) rest (freeCols G c)
  return ⟨leafExponent (Components.entry (componentTable G k) pat) hx hz eX eZ,
    sideIndices G (Record.cx rec) xs k hx (36-k) (Record.order rec) (freeRows G c) ++
      sideIndices G (Record.cy rec) ys k hz (36-k) rest (freeCols G c)⟩

noncomputable def profile (G : Consts) (o : LeafOutput) : Profile :=
  (decodeProfile G o.cylinder o.encoded o.k).getD ⟨0, []⟩

private theorem decode_at_trace {G : Consts} {c : Cyl} {r k v f : ℕ}
    (t : LeafTrace G c r k v f) :
    decodeProfile G c r k = some ⟨t.exponent,
      sideIndices G (Record.cx r) (Record.xs r) k (hSum (freeRows G c) k (Record.xs r))
        (36-k) (Record.order r) (freeRows G c) ++
      sideIndices G (Record.cy r) (Record.ys r) k (hSum (freeCols G c) k (Record.ys r))
        (36-k) t.rest (freeCols G c)⟩ := by
  simp only [decodeProfile, t.maskX, t.maskY, t.rectangle, bind, pure, Option.bind,
    ← cLoop_rest t.loopX, sideExponent, ← cLoop_exponent t.loopX, ← cLoop_exponent t.loopY,
    LeafTrace.exponent]

theorem profile_length {G : Consts} {o : LeafOutput}
    (h : leafCheck G o.cylinder o.encoded = some (o.k, o.value, o.free)) :
    (profile G o).indices.length = 2 * (36-o.k) := by
  simp only [profile, decode_at_trace (o.checkedTrace G h), Option.getD_some,
    List.length_append, side_length, two_mul]

/-- The two products agree for every pair of factor tables (ordinary, cover). -/
theorem profile_product {G : Consts} {o : LeafOutput}
    (h : leafCheck G o.cylinder o.encoded = some (o.k, o.value, o.free))
    (H : OrientedGraph (Fin 36)) (hG : AdjacencyCounts G (graphAdj H))
    (hf : FreeDegreeCounts G o.cylinder) (m rho : ℕ → ℝ) :
    ((profile G o).indices.map (evalIndex m rho)).prod =
      recordProduct H (freePairs G o.cylinder) (o.mathRecord G) m rho := by
  let t := o.checkedTrace G h
  rw [LeafOutput.mathRecord_eq h, ← t.product_eq_recordProduct H hG hf]
  simp only [profile, decode_at_trace t, Option.getD_some, List.map_append, List.prod_append,
    side_product, LeafTrace.product]

theorem profile_exponent {G : Consts} {o : LeafOutput}
    (h : leafCheck G o.cylinder o.encoded = some (o.k, o.value, o.free))
    (H : OrientedGraph (Fin 36)) (hG : AdjacencyCounts G (graphAdj H))
    (hf : FreeDegreeCounts G o.cylinder)
    (hc : IsClassDatum (decM G.EM) (decM o.cylinder.pm, decM o.cylinder.am))
    (ht : ValidComponentTables G) :
    (profile G o).exponent =
      recordExp H (freePairs G o.cylinder) (witV (o.mathRecord G).w) (witW (o.mathRecord G).w)
        (o.mathRecord G).ordX (o.mathRecord G).ordZ +
        2 * twoCycleCount (witnessIdx (decM o.cylinder.pm) (o.mathRecord G).w) := by
  let t := o.checkedTrace G h
  rw [LeafOutput.mathRecord_eq h, profile, decode_at_trace t]
  exact t.exponent_eq_recordExp H hG hf hc (ht _ _ t.admissible t.pattern_lt t.pattern_diagZero)

private theorem integrated_degrees (G : Consts) {n r mask T acc rest out : ℕ}
    (h : uLoop G n r mask T acc = some (rest, out)) :
    ∀ i ∈ integratedIndices G n r T, i.2 ≤ G.d := by
  induction n generalizing r mask T acc with
  | zero => simp [integratedIndices]
  | succ n ih =>
    rw [uLoop_succ] at h
    simp only [Bool.cond_eq_ite] at h
    split at h
    · cases h
    · split at h
      next hs =>
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · simpa using hs
        · exact ih h i hi
      next => cases h

private theorem side_degrees (G : Consts) {FTr C wl k hw n r mask T acc rest ex out : ℕ}
    (h : cLoop G FTr C wl k hw n r mask T acc = some (rest, ex, out)) :
    ∀ i ∈ sideIndices G C wl k hw n r T, i.2 ≤ G.d := by
  induction n generalizing r mask T acc with
  | zero => simp [sideIndices]
  | succ n ih =>
    rw [cLoop_succ] at h
    simp only [Bool.cond_eq_ite] at h
    split at h
    next hc =>
      rw [sideIndices, ite_eq_left hc]
      split at h
      · cases h
      · split at h
        next hs =>
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · simpa using hs
          · exact ih h i hi
        next => cases h
    next hc =>
      rw [sideIndices, ite_eq_right hc]
      split at h
      · split at h
        · cases h
        next _ _ hu => exact integrated_degrees G hu
      · cases h

theorem profile_degrees {G : Consts} {o : LeafOutput}
    (h : leafCheck G o.cylinder o.encoded = some (o.k, o.value, o.free)) :
    ∀ i ∈ (profile G o).indices, i.2 ≤ G.d := by
  let t := o.checkedTrace G h
  intro i hi
  simp only [profile, decode_at_trace t, Option.getD_some, List.mem_append] at hi
  exact hi.elim (side_degrees G t.loopX i) (side_degrees G t.loopY i)

def weight (base : Bool → ℕ → ℕ) (p : Profile) : ℕ :=
  2 ^ (p.exponent / 2) * (p.indices.map (fun i => base i.1 i.2)).prod

def evenWeight (base : Bool → ℕ → ℕ) (p : Profile) : ℕ :=
  if p.exponent % 2 = 1 then 0 else weight base p

def oddWeight (base : Bool → ℕ → ℕ) (p : Profile) : ℕ :=
  if p.exponent % 2 = 1 then weight base p else 0

private theorem scaled_product (base : Bool → ℕ → ℕ) (price : FactorIndex → ℝ)
    (ip : List FactorIndex) (hn : ∀ i, 0 ≤ price i)
    (hb : ∀ i ∈ ip, price i ≤ base i.1 i.2 / (2:ℝ)^48) :
    (ip.map price).prod ≤ ((ip.map (fun i => base i.1 i.2)).prod : ℕ) / (2:ℝ)^(48*ip.length) := by
  induction ip with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_mul]
    calc
      _ ≤ (base a.1 a.2 / (2:ℝ)^48) *
            (((l.map (fun i => base i.1 i.2)).prod : ℕ) / (2:ℝ)^(48*l.length)) :=
          mul_le_mul (hb _ (by simp)) (ih (fun i hi => hb i (List.mem_cons_of_mem _ hi)))
            (List.prod_nonneg (by intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hn i)) (by positivity)
      _ = _ := by rw [Nat.mul_add, Nat.mul_one, pow_add]; ring

/-- The uncompleted leaf price in the paper is bounded by the two integer parity
contributions computed from this particular checked witness and the 48-bit bases. -/
theorem historical_price_le {G : Consts} {o : LeafOutput}
    (h : leafCheck G o.cylinder o.encoded = some (o.k, o.value, o.free))
    (H : OrientedGraph (Fin 36)) (sgn : Fin 36 → Fin 36 → ℤ)
    (hG : AdjacencyCounts G (graphAdj H)) (hf : FreeDegreeCounts G o.cylinder)
    (hc : IsClassDatum (decM G.EM) (decM o.cylinder.pm, decM o.cylinder.am))
    (ht : ValidComponentTables G) {q : ℝ} (hq : 0 < q) (he : gpEhat H q 36 < 1)
    (base : Bool → ℕ → ℕ)
    (hm : ∀ s ≤ G.d, Real.sqrt (grLeafFm H sgn (grGraded q) q 36 (gpEhat H q 36) s)
      ≤ base false s / (2:ℝ)^48)
    (hr : ∀ s ≤ G.d, Real.sqrt (grLeafFrho H sgn (grGraded q) q 36 (gpEhat H q 36) s)
      ≤ base true s / (2:ℝ)^48) :
    UpperCapsPaper.historicalLeafPrice H sgn q (decM G.EM) (decM o.cylinder.pm, decM o.cylinder.am)
      (o.mathRecord G) ≤
      (evenWeight base (profile G o) + Real.sqrt 2 * oddWeight base (profile G o)) /
        (2:ℝ)^(96*(36-o.k)) := by
  let m := grLeafFm H sgn (grGraded q) q 36 (gpEhat H q 36)
  let rho := grLeafFrho H sgn (grGraded q) q 36 (gpEhat H q 36)
  let p := profile G o
  let R := o.mathRecord G
  let f := evalIndex (fun s => Real.sqrt (m s)) (fun s => Real.sqrt (rho s))
  have hbound := scaled_product base f p.indices
    (fun i => by dsimp [f, evalIndex]; split <;> exact Real.sqrt_nonneg _)
    (fun i hi => by
      obtain ⟨b, s⟩ := i
      cases b
      · exact hm s (profile_degrees h _ hi)
      · exact hr s (profile_degrees h _ hi))
  change Real.sqrt ((2:ℝ) ^ (recordExp H (freePairs G o.cylinder) (witV R.w) (witW R.w)
    R.ordX R.ordZ + 2 * twoCycleCount (witnessIdx (decM o.cylinder.pm) R.w)) *
    recordProduct H (freePairs G o.cylinder) R m rho) ≤ _
  dsimp only [R]
  rw [← profile_exponent h H hG hf hc ht, Real.sqrt_mul (by positivity)]
  rw [← recordProduct_sqrt H _ _ (gp_leafFm_nonneg H sgn hq 36 he) (gp_leafFrho_nonneg H sgn hq 36 he),
    ← profile_product h H hG hf]
  have hlen : 48 * p.indices.length = 96 * (36-o.k) := by
    change 48 * (profile G o).indices.length = _
    rw [profile_length h]
    ring
  rw [hlen] at hbound
  refine (mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)).trans_eq ?_
  change Real.sqrt ((2:ℝ)^p.exponent) * _ =
    (evenWeight base p + Real.sqrt 2 * oddWeight base p) / _
  rw [sqrt_two_pow]
  by_cases he : p.exponent % 2 = 1 <;>
    simp only [he, ite_true, ite_false, evenWeight, oddWeight, weight, Nat.cast_zero, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, zero_add, mul_zero, add_zero, one_mul] <;> ring

end Sarkozy.Supplement.PartitionData
