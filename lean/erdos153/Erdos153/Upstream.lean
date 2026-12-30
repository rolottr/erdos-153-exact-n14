import Erdos153.Partial
import FormalConjectures.ErdosProblems.«153»

/-! Applying the partial theorems to the pinned upstream infimum. -/

open scoped Pointwise
open Finset Filter

namespace Erdos153

lemma f_eq (n : ℕ) :
    f n = ⨅ A : {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)}, meanGap A.val := by
  unfold f meanGap cost
  congr 1
  funext A
  dsimp only
  congr 1
  refine sum_bij' (s := (univ : Finset (Set.Ico 1 ((A.val+A.val).card))))
    (t := range ((A.val+A.val).card-1)) (fun i _ => i.val-1)
    (fun j hj => ⟨j+1, by have := mem_range.mp hj; constructor <;> omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro i _
    have := i.property.1
    have := i.property.2
    exact mem_range.mpr (by omega)
  · intros; exact mem_univ _
  · intro i _
    apply Subtype.ext
    have := i.property.1
    dsimp; omega
  · intros; simp
  · intro i _
    have h := i.property.1
    have h' := i.property.2
    simp only [Nat.sub_add_cancel h, point, dite_eq_left h', dite_eq_left (show i.val-1 < (A.val+A.val).card by omega)]

theorem upstream_reduction (c : ℕ) (hc : 0 < c) :
    Tendsto f atTop atTop ↔ remainingGoal c := by
  have he : f = lowerEnvelope := funext f_eq
  rw [he]
  exact reduction c hc

end Erdos153
