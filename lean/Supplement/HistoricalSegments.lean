module

public import Supplement.PartitionDataReplay

/-! # Replaying a historical tree across an internal split

A segment may start or end inside a tree. The complete machine state, including
the pending absent children, is carried to the next segment. Both the checked
transition and the sequence of physical leaf profiles compose at that state.
-/

@[expose] public section

namespace Sarkozy.HistoricalSegments

open Sarkozy.F3Kernel Sarkozy.Supplement.PartitionData

theorem run_append_of_some {G : Consts} {st mid : St} {xs : List ℕ}
    (hx : run G xs st = some mid) (ys : List ℕ) :
    run G (xs ++ ys) st = run G ys mid := by
  induction xs generalizing st with
  | nil => rw [run_nil, Option.some.injEq] at hx; subst mid; rfl
  | cons x xs ih =>
    rw [run_cons] at hx
    cases hstep : step G st x with
    | none => rw [hstep] at hx; cases hx
    | some s =>
      rw [hstep, Option.bind_some] at hx
      rw [List.cons_append, run_cons, hstep, Option.bind_some, ih hx]

theorem outputs_append {G : Consts} {st mid : St} {xs : List ℕ}
    (hx : run G xs st = some mid) (ys : List ℕ) :
    leafOutputs G (xs ++ ys) st = leafOutputs G xs st ++ leafOutputs G ys mid := by
  induction xs generalizing st with
  | nil => rw [run_nil, Option.some.injEq] at hx; subst mid; rfl
  | cons x xs ih =>
    rw [run_cons] at hx
    cases hstep : step G st x with
    | none => rw [hstep] at hx; cases hx
    | some s =>
      rw [hstep, Option.bind_some] at hx
      simp only [List.cons_append, leafOutputs, hstep, ih hx, List.append_assoc]

noncomputable def profilesAt (G : Consts) (st : St) (tokens : List ℕ) : List (ℕ × Profile) :=
  (leafOutputs G tokens st).map fun o => (o.k, profile G o)

theorem profiles_append {G : Consts} {st mid : St} {xs : List ℕ}
    (hx : run G xs st = some mid) (ys : List ℕ) :
    profilesAt G st (xs ++ ys) = profilesAt G st xs ++ profilesAt G mid ys := by
  simp only [profilesAt, outputs_append hx, List.map_append]

theorem parity_append (as bs : List (ℕ × Profile)) (base : Bool → ℕ → ℕ) (k : ℕ) (odd : Bool) :
    paritySum (as ++ bs) base k odd = paritySum as base k odd + paritySum bs base k odd := by
  simp only [paritySum, List.map_append, List.sum_append]

/-- A complete state transition with an arbitrary checked projection of every
leaf. Projection equality is ordered and retains multiplicity. -/
structure Segment {α : Type*} (G : Consts) (project : ℕ × Profile → α)
    (st mid : St) (tokens : List ℕ) (rows : List α) : Prop where
  transition : run G tokens st = some mid
  values : (profilesAt G st tokens).map project = rows

theorem Segment.append {α : Type*} {G : Consts} {f : ℕ × Profile → α} {a b c : St}
    {xs ys : List ℕ} {rs ss : List α} (s : Segment G f a b xs rs) (t : Segment G f b c ys ss) :
    Segment G f a c (xs ++ ys) (rs ++ ss) :=
  ⟨(run_append_of_some s.transition ys).trans t.transition, by
    rw [profiles_append s.transition, List.map_append, s.values, t.values]⟩

theorem Segment.replay {α : Type*} {G : Consts} {f : ℕ × Profile → α} {mid : St}
    {xs : List ℕ} {rs : List α} (s : Segment G f (startState 0) mid xs rs) :
    (replayProfiles G xs).map f = rs := s.values

/-- Finish only after checking the pending stack and both independently accumulated
masses. A segment ending at an internal node cannot close a certificate chunk. -/
theorem chunk_of_run {G : Consts} {lo : ℕ} {xs : List ℕ} {st : St}
    (h : run G xs (startState lo) = some st) (hcur : st.cur = none)
    (hstack : st.stack = []) (hm : st.cmass = st.lmass) :
    chunk G lo xs = some ⟨st.s2, st.s3, st.s4, st.cmass, st.nl, st.last⟩ := by
  unfold chunk
  unfold startState at h
  simp only [h, hcur, hstack, hm, Nat.beq_refl, Bool.cond_true]

end Sarkozy.HistoricalSegments
