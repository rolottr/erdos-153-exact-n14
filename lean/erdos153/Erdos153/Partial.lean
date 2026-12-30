import FormalConjecturesUtil

/-! # Sidon sumset gaps from small translate supports

The finite criterion, its progression application and the remaining uniform problem.
-/

open scoped Pointwise
open Finset Filter

namespace Erdos153

/- Second moment and a dual inequality for Sidon translates. -/

private noncomputable def ind (B : Finset ℕ) (x : ℕ) : ℝ := if x ∈ B then 1 else 0

private lemma sum_ind {X B : Finset ℕ} (h : B ⊆ X) :
    ∑ x ∈ X, ind B x = (B.card : ℝ) := by
  simp [ind, inter_eq_right.mpr h]

private def shift (B : Finset ℕ) (u : ℕ) := B.image (· + u)

private lemma shift_sub {A B U : Finset ℕ} (h : B ⊆ A) {u : ℕ} (hu : u ∈ U) :
    shift B u ⊆ A + U := by
  intro x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  exact mem_add.mpr ⟨_, h hb, _, hu, rfl⟩

private lemma shift_card (A : Finset ℕ) (u : ℕ) : (shift A u).card = A.card :=
  card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

private lemma common {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) {u v : ℕ} (hne : v ≠ u) :
    (shift A u ∩ shift A v).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hu,hv⟩ := mem_inter.mp hx
  obtain ⟨hu',hv'⟩ := mem_inter.mp hy
  obtain ⟨a,ha,ha'⟩ := mem_image.mp hu
  obtain ⟨b,hb,hb'⟩ := mem_image.mp hv
  obtain ⟨c,hc,hc'⟩ := mem_image.mp hu'
  obtain ⟨d,hd,hd'⟩ := mem_image.mp hv'
  rcases hA a ha b hb d hd c hc (by omega) with h | h <;> omega

private noncomputable def wt (A U : Finset ℕ) (x : ℕ) := ∑ u ∈ U, ind (shift A u) x

private lemma energy {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) (U : Finset ℕ) :
    ∑ x ∈ A + U, wt A U x ^ 2 ≤ (U.card : ℝ) * (A.card + (U.card : ℝ)) := by
  have prod (u v x : ℕ) :
      ind (shift A u) x * ind (shift A v) x = ind (shift A u ∩ shift A v) x := by
    simp [ind, mem_inter]; split_ifs <;> simp_all
  simp only [wt, sq, sum_mul, mul_sum, prod]
  rw [sum_comm]
  calc
    _ ≤ ∑ _u ∈ U, ((A.card : ℝ) + U.card) := by
      refine sum_le_sum ?_
      intro u hu
      rw [sum_comm]
      calc
        _ ≤ ∑ v ∈ U, ((if v = u then (A.card : ℝ) else 0) + 1) := by
          refine sum_le_sum ?_
          intro v hv
          rw [sum_ind (Subset.trans inter_subset_right (shift_sub (Subset.refl A) hu))]
          by_cases h : v = u
          · subst v
            simp [shift_card]
          · simp only [ite_eq_right h, zero_add]
            exact_mod_cast common hA (Ne.symm h)
        _ = _ := by simp [sum_add_distrib, hu]
    _ = _ := by simp [mul_add]

private lemma captured {A B : Finset ℕ} (hB : B ⊆ A) (U : Finset ℕ) :
    (U.card : ℝ) * B.card ≤ ∑ x ∈ A + U, wt A U x * ind (B+U) x := by
  simp only [wt, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ _u ∈ U, (B.card : ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro u hu
      rw [← shift_card B u, ← sum_ind (shift_sub hB hu)]
      refine sum_le_sum ?_
      intro x _
      by_cases hx : x ∈ shift B u
      · have hb := shift_sub (Subset.refl B) hu hx
        have ha : x ∈ shift A u := image_mono (· + u) hB hx
        simp [ind, hx, hb, ha]
      · simp only [ind, ite_eq_right hx]
        split_ifs <;> norm_num

private lemma dual (k h w p r : ℝ) (hp : p = 0 ∨ p = 1) (hr : r = 0 ∨ r = 1) :
    2*k*h*(w*p+w*r) ≤ k^2*w^2 + h^2*(p+3*r) := by
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;>
    nlinarith [sq_nonneg (k*w-h), sq_nonneg (k*w-2*h), sq_nonneg (k*w)]

theorem translate_bound {A B E : Finset ℕ} (hA : IsSidon (A : Set ℕ)) (hB : B ⊆ A)
    (hE : E ⊆ A) (U : Finset ℕ) :
    2*(B.card : ℝ)*E.card*U.card ≤ A.card*(B.card : ℝ)^2 +
      U.card*(((B+U).card : ℝ) - (B.card : ℝ)^2 + 3*(E+U).card) := by
  rcases U.eq_empty_or_nonempty with rfl | hu
  · simp; positivity
  let k := (B.card : ℝ)
  let h := (U.card : ℝ)
  have hp : 0 < h := by unfold h; exact_mod_cast hu.card_pos
  have sub {F : Finset ℕ} (hf : F ⊆ A) : F+U ⊆ A+U := by
    intro x hx
    obtain ⟨a,ha,u,hux,rfl⟩ := mem_add.mp hx
    exact mem_add.mpr ⟨_, hf ha, _, hux, rfl⟩
  have hi (F : Finset ℕ) (x : ℕ) : ind F x = 0 ∨ ind F x = 1 := by
    unfold ind; split <;> simp
  have hs := sum_le_sum (s := A+U) (fun x _ =>
    dual k h (wt A U x) _ _ (hi (B+U) x) (hi (E+U) x))
  simp only [sum_add_distrib, ← mul_sum, sum_ind (sub hB), sum_ind (sub hE)] at hs
  have hh := (mul_le_mul_of_nonneg_left (add_le_add (captured hB U) (captured hE U))
    (show 0 ≤ 2*k*h by unfold k; positivity)).trans hs
  have hh' := hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left (energy hA U)
    (sq_nonneg k)) _)
  apply le_of_mul_le_mul_left _ hp
  unfold k h at *
  linarith only [hh']

/- Clipping sorted sumset gaps and summing disjoint lower bounds. -/

noncomputable section

def point (S : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : i < S.card then ((S.orderIsoOfFin rfl) ⟨i, hi⟩).val else 0

lemma point_mem {S : Finset ℕ} {i : ℕ} (hi : i < S.card) : point S i ∈ S := by
  rw [point, dite_eq_left hi]
  exact Subtype.property _

lemma point_strict {S : Finset ℕ} {i j : ℕ} (hij : i < j) (hj : j < S.card) :
    point S i < point S j := by
  rw [point, point, dite_eq_left hj, dite_eq_left (hij.trans hj)]
  exact (S.orderIsoOfFin rfl).strictMono (show (⟨i, hij.trans hj⟩ : Fin S.card) < ⟨j,hj⟩ from hij)

private lemma limits {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    point S 0 ≤ x ∧ x ≤ point S (S.card-1) := by
  obtain ⟨i,hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨x,hx⟩
  have hp := i.isLt
  have he : point S i.val = x := by
    rw [point, dite_eq_left hp]
    exact congrArg Subtype.val hi
  constructor
  · rcases (Nat.zero_le i.val).eq_or_lt with h|h
    · rw [h,he]
    · exact (point_strict h hp).le.trans_eq he
  · rcases (show i.val ≤ S.card-1 by omega).eq_or_lt with h|h
    · rw [← h, he]
    · exact he.symm.trans_le (point_strict h (by omega : S.card-1 < S.card)).le

def cost (S : Finset ℕ) : ℝ :=
  ∑ i ∈ range (S.card - 1), ((point S (i+1) : ℝ) - point S i)^2

def meanGap (A : Finset ℕ) : ℝ := cost (A+A) / (A+A).card

theorem diameter_bound {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≤ b) :
    4*((b : ℝ)-a)^2 ≤ ((A+A).card : ℝ) * cost (A+A) := by
  let S := A + A
  let s (i : ℕ) := (point S i : ℝ)
  let g (i : ℕ) := s (i+1) - s i
  have hlo : s 0 ≤ a + (a : ℝ) := by
    unfold s
    exact_mod_cast (limits (S := S) (mem_add.mpr ⟨a,ha,a,ha,rfl⟩)).1
  have hhi : (b : ℝ) + b ≤ s (S.card-1) := by
    unfold s
    exact_mod_cast (limits (S := S) (mem_add.mpr ⟨b,hb,b,hb,rfl⟩)).2
  have hh : (a : ℝ) ≤ b := by exact_mod_cast hab
  have he : 2*((b : ℝ)-a) ≤ ∑ i ∈ range (S.card-1), g i := by
    unfold g
    rw [sum_range_sub]
    linarith
  have hu := sum_mul_sq_le_sq_mul_sq (range (S.card-1)) (fun _ => (1:ℝ)) g
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hu
  have ht : (↑(S.card-1) : ℝ) ≤ S.card := by exact_mod_cast Nat.sub_le S.card 1
  calc
    _ = (2*((b : ℝ)-a))^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by linarith) he 2
    _ ≤ _ := hu
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)

def edgeSet (A : Finset ℕ) (a L : ℕ) := A.filter (· < a+2*L)

private def clip (l r x : ℕ) : ℝ := ↑(min x r) - (min x l : ℕ)

private def cut (S : Finset ℕ) (l r i : ℕ) :=
  clip l r (point S (i+1)) - clip l r (point S i)

private lemma cut_nonneg {S : Finset ℕ} {l r i : ℕ} (hl : l ≤ r) (hi : i ∈ range (S.card-1)) :
    0 ≤ cut S l r i := by
  have hi' := mem_range.mp hi
  have hx : point S i < point S (i+1) := point_strict (Nat.lt_succ_self i) (show i+1 < S.card by omega)
  unfold cut clip
  have h : ((min (point S i) r : ℕ) : ℝ) + ↑(min (point S (i+1)) l) ≤
      ↑(min (point S (i+1)) r) + (min (point S i) l : ℕ) := by
    exact_mod_cast (show min (point S i) r + min (point S (i+1)) l ≤
      min (point S (i+1)) r + min (point S i) l by omega)
  linarith

private lemma clip_charge {A : Finset ℕ} {a b L : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hmin : ∀ x ∈ A, a ≤ x) (hL : a+L ≤ b) :
    (L : ℝ)^2 ≤ ((edgeSet A a L).card : ℝ)^2 *
      ∑ i ∈ range ((A+A).card-1), cut (A+A) (2*a+L) (2*a+2*L) i ^ 2 := by
  let S := A + A
  let l := 2*a+L
  let r := 2*a+2*L
  let I := range (S.card - 1)
  let J := I.filter fun i => point S i < r
  let E := edgeSet A a L
  have hcard : J.card ≤ (E+E).card := by
    apply card_le_card_of_injOn (point S)
    · intro i hi
      obtain ⟨hi',hx⟩ := mem_filter.mp hi
      have := mem_range.mp hi'
      obtain ⟨x,hx',y,hy,hxy⟩ := mem_add.mp (point_mem (show i < S.card by omega))
      have := hmin x hx'
      have := hmin y hy
      unfold r at hx
      change x+y = point S i at hxy
      exact mem_add.mpr ⟨x, mem_filter.mpr ⟨hx', by omega⟩,
        y, mem_filter.mpr ⟨hy, by omega⟩, hxy⟩
    · intro i hi j hj he
      have hi' := mem_range.mp (mem_filter.mp hi).1
      have hj' := mem_range.mp (mem_filter.mp hj).1
      rcases lt_trichotomy i j with hij | hij | hij
      · exact absurd he (point_strict hij (by omega : j < S.card)).ne
      · exact hij
      · exact absurd he.symm (point_strict hij (by omega : i < S.card)).ne
  have hsum : ∑ i ∈ J, cut S l r i = L := by
    calc
      _ = ∑ i ∈ I, cut S l r i := by
        apply sum_subset (filter_subset _ _)
        intro i hi hnot
        have hge : r ≤ point S i := le_of_not_gt (fun h => hnot (mem_filter.mpr ⟨hi,h⟩))
        have hi' := mem_range.mp hi
        have hge' := hge.trans (point_strict (Nat.lt_succ_self i)
          (show i+1 < S.card by omega)).le
        have hlr : l ≤ r := by unfold l r; omega
        simp [cut, clip, min_eq_right hge, min_eq_right hge', min_eq_right (hlr.trans hge),
          min_eq_right (hlr.trans hge')]
      _ = _ := by
        have hlo := (limits (S := S) (mem_add.mpr ⟨a,ha,a,ha,rfl⟩)).1
        have hhi := (limits (S := S) (mem_add.mpr ⟨b,hb,b,hb,rfl⟩)).2
        unfold I cut
        rw [sum_range_sub (fun i => clip l r (point S i))]
        unfold clip l r
        rw [min_eq_right (by omega), min_eq_right (by omega),
          min_eq_left (by omega), min_eq_left (by omega)]
        push_cast
        ring
  have hc : (J.card : ℝ) ≤ (E.card : ℝ)^2 := by
    exact_mod_cast (show J.card ≤ E.card^2 by rw [sq]; exact hcard.trans card_add_le)
  have hcauchy := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (cut S l r)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hsum] at hcauchy
  exact hcauchy.trans (mul_le_mul hc (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)) (by positivity) (by positivity))

private lemma disjoint_charge (S : Finset ℕ) (p : ℕ → ℕ) (hp : Monotone p) (q : ℕ) :
    ∑ j ∈ range q, ∑ i ∈ range (S.card-1), cut S (p j) (p (j+1)) i ^ 2 ≤ cost S := by
  unfold cost
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  let d (j : ℕ) : ℝ := ↑(min (point S (i+1)) (p j)) - (min (point S i) (p j) : ℕ)
  have he (j : ℕ) : cut S (p j) (p (j+1)) i = d (j+1) - d j := by
    unfold cut clip d
    ring
  have hn (j : ℕ) (_ : j ∈ range q) : 0 ≤ cut S (p j) (p (j+1)) i :=
    cut_nonneg (hp (Nat.le_succ j)) hi
  apply (sum_sq_le_sq_sum_of_nonneg hn).trans
  refine pow_le_pow_left₀ (sum_nonneg hn) ?_ 2
  simp only [he, sum_range_sub]
  have hi' := mem_range.mp hi
  have hx : point S i < point S (i+1) := point_strict (Nat.lt_succ_self i)
    (show i+1 < S.card by omega)
  have h0 : 0 ≤ d 0 := by
    unfold d
    rw [sub_nonneg]
    exact_mod_cast min_le_min hx.le (le_refl (p 0))
  apply (sub_le_self _ h0).trans
  unfold d
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  exact_mod_cast (show min (point S (i+1)) (p q) + point S i ≤
    point S (i+1) + min (point S i) (p q) by omega)

theorem dyadic_bound {A : Finset ℕ} {a b L q : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hmin : ∀ x ∈ A, a ≤ x) (hL : 0 < L)
    (hdiam : ∀ j < q, a + L*2^j ≤ b) (M : ℝ)
    (hM : ∀ j < q, M * ((edgeSet A a (L*2^j)).card : ℝ)^2 ≤ (↑(L*2^j : ℕ) : ℝ)^2) :
    q*M ≤ cost (A+A) := by
  let p (j : ℕ) := 2*a + L*2^j
  have hp : Monotone p := by
    intro i j hij
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij)) _
  apply le_trans _ (disjoint_charge (A+A) p hp q)
  rw [← nsmul_eq_mul, ← card_range q, ← sum_const]
  simp only [card_range]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have hm : 0 < (edgeSet A a (L*2^j)).card := by
    apply card_pos.mpr
    exact ⟨a, mem_filter.mpr ⟨ha, Nat.lt_add_of_pos_right (by positivity)⟩⟩
  have he : p (j+1) = 2*a + 2*(L*2^j) := by unfold p; ring
  rw [he]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((edgeSet A a (L*2^j)).card : ℝ)^2 by positivity)
  rw [mul_comm _ M]
  exact (hM j hj').trans (clip_charge ha hb hmin (hdiam j hj'))

end

/- A sufficient condition for large mean squared gaps. -/

/-- At scale L we allow a new ambient Sidon set, core and set of shifts. -/
def hasCore (A : Finset ℕ) (c L : ℕ) : Prop :=
  ∃ T B U : Finset ℕ, A ⊆ T ∧ IsSidon (T : Set ℕ) ∧ B ⊆ T ∧
    A.card ≤ c * B.card ∧ U.Nonempty ∧ (∀ u ∈ U, u < L) ∧
    T.card * B.card^2 ≤ U.card * L ∧ (B+U).card ≤ B.card^2 + 2*L

lemma edge_bound {A : Finset ℕ} {a L c : ℕ} (hmin : ∀ x ∈ A, a ≤ x)
    (hc : hasCore A c L) :
    (A.card : ℝ) * (edgeSet A a L).card ≤ 6*c*(L : ℝ) := by
  obtain ⟨T,B,U,hAT,hT,hB,hk,hu,hU,hsize,hQ⟩ := hc
  let E := edgeSet A a L
  have hE : E ⊆ T := Subset.trans (filter_subset _ _) hAT
  have hw : (E+U).card ≤ 3*L := by
    have hs : E+U ⊆ Ico a (a+3*L) := by
      intro x hx
      obtain ⟨e,he,u,hu',rfl⟩ := mem_add.mp hx
      obtain ⟨he',hlt⟩ := mem_filter.mp he
      have := hmin e he'
      have := hU u hu'
      exact mem_Ico.mpr (by omega)
    exact (card_le_card hs).trans (by rw [Nat.card_Ico]; omega)
  have he := translate_bound hT hB hE U
  have hh : 0 < (U.card : ℝ) := by exact_mod_cast hu.card_pos
  have h1 : (T.card : ℝ) * (B.card : ℝ)^2 ≤ U.card * (L : ℝ) := by exact_mod_cast hsize
  have h2 : ((B+U).card : ℝ) ≤ (B.card : ℝ)^2 + 2*L := by exact_mod_cast hQ
  have h3 : ((E+U).card : ℝ) ≤ 3*(L : ℝ) := by exact_mod_cast hw
  have h4 : (B.card : ℝ) * E.card ≤ 6*(L : ℝ) := by
    apply le_of_mul_le_mul_left _ hh
    linarith only [he, h1, mul_le_mul_of_nonneg_left h2 hh.le, mul_le_mul_of_nonneg_left h3 hh.le]
  calc
    _ ≤ ((c : ℝ)*B.card) * E.card := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk) (by positivity)
    _ = c * ((B.card : ℝ) * E.card) := by ring
    _ ≤ c * (6*(L : ℝ)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- A finite certificate implies the stated lower bound with the upstream denominator. -/
theorem core_bound {A : Finset ℕ} {a b L q c : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hmin : ∀ x ∈ A, a ≤ x) (hL : 0 < L) (hc : 0 < c)
    (hdiam : ∀ j < q, a + L*2^j ≤ b) (hcore : ∀ j < q, hasCore A c (L*2^j)) :
    (q : ℝ) / (36 * (c : ℝ)^2) ≤ meanGap A := by
  have h : ∀ j < q, ((A.card : ℝ)^2 / (36 * (c : ℝ)^2)) *
      ((edgeSet A a (L*2^j)).card : ℝ)^2 ≤ (↑(L*2^j : ℕ) : ℝ)^2 := by
    intro j hj
    have h1 := edge_bound hmin (hcore j hj)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) h1 2]
  have h2 := dyadic_bound ha hb hmin hL hdiam _ h
  have ht : 0 < ((A+A).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (A+A).Nonempty from ⟨_,mem_add.mpr ⟨a,ha,a,ha,rfl⟩⟩)
  have hcard : ((A+A).card : ℝ) ≤ (A.card : ℝ)^2 := by
    rw [sq]
    exact_mod_cast card_add_le
  unfold meanGap
  rw [le_div_iff₀ ht]
  apply le_trans _ h2
  calc
    _ ≤ ((q : ℝ) / (36 * (c : ℝ)^2)) * (A.card : ℝ)^2 :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = _ := by ring

/-- The order of quantifiers permits every witness except c to depend on the target q. -/
theorem tendsto_of_cores (A : ℕ → Finset ℕ) (c : ℕ) (hc : 0 < c)
    (h : ∀ q : ℕ, ∀ᶠ n in atTop, ∃ a b L : ℕ, a ∈ A n ∧ b ∈ A n ∧
      (∀ x ∈ A n, a ≤ x) ∧ 0 < L ∧ (∀ j < q, a + L*2^j ≤ b) ∧
      (∀ j < q, hasCore (A n) c (L*2^j))) :
    Tendsto (fun n => meanGap (A n)) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨q,hq⟩ := exists_nat_gt (M * (36 * (c : ℝ)^2))
  filter_upwards [h q] with n hn
  obtain ⟨a,b,L,ha,hb,hmin,hL,hd,hc'⟩ := hn
  exact ((le_div_iff₀ (by positivity : 0 < 36 * (c : ℝ)^2)).mpr hq.le).trans
    (core_bound ha hb hmin hL hc hd hc')

/- Arithmetic progressions as witnesses to the translate criterion. -/

/-- B lies in an integer progression with step d and at most |B|²+r+1 sites. -/
def inProgression (B : Finset ℕ) (d r : ℕ) : Prop :=
  ∃ x : ℕ, ∀ b ∈ B, ∃ i ≤ B.card^2+r, b = x+i*d

theorem progression_core {A T B : Finset ℕ} {d r c L : ℕ}
    (hAT : A ⊆ T) (hT : IsSidon (T : Set ℕ)) (hB : B ⊆ T)
    (hc : A.card ≤ c*B.card) (hp : inProgression B d r)
    (hd : 0 < d) (hr : r ≤ L) (hL : 0 < L)
    (hsize : T.card * B.card^2 * d ≤ L^2) : hasCore A c L := by
  obtain ⟨x,hx⟩ := hp
  let h := (L-1)/d + 1
  let U := (range h).image (· * d)
  have he : U.card = h := by
    unfold U
    rw [card_image_of_injective, card_range]
    exact fun _ _ he => Nat.eq_of_mul_eq_mul_right hd he
  have hh : h ≤ L := by unfold h; have := Nat.div_le_self (L-1) d; omega
  have hl : L ≤ h*d := by
    have := (Nat.div_lt_iff_lt_mul hd).mp (show (L-1)/d < h by unfold h; omega)
    omega
  refine ⟨T,B,U,hAT,hT,hB,hc,card_pos.mp (he.symm ▸ (show 0 < h from Nat.succ_pos _)),?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hi' := mem_range.mp hi
    have hi'' : i ≤ (L-1)/d := by unfold h at hi'; omega
    have := (Nat.le_div_iff_mul_le hd).mp hi''
    omega
  · rw [he]
    apply Nat.le_of_mul_le_mul_right _ hd
    exact hsize.trans (by
      calc
        L^2 = L*L := sq L
        _ ≤ h*d*L := Nat.mul_le_mul_right L hl
        _ = h*L*d := by ring)
  · let V := (range (B.card^2+r+h)).image (fun i => x+i*d)
    have hsub : B+U ⊆ V := by
      intro y hy
      obtain ⟨b,hb,u,hu,rfl⟩ := mem_add.mp hy
      obtain ⟨i,hi,rfl⟩ := hx b hb
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      have := mem_range.mp hj
      exact mem_image.mpr ⟨i+j, mem_range.mpr (by omega), by ring⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_range]; omega))

lemma sidon_span {A : Finset ℕ} {a b : ℕ} (hA : IsSidon (A : Set ℕ))
    (hmin : ∀ x ∈ A, a ≤ x) (hmax : ∀ x ∈ A, x ≤ b) :
    A.card^2 ≤ 4*(b-a)+2 := by
  let g (xy : ℕ × ℕ) := (xy.1+xy.2, decide (xy.1 ≤ xy.2))
  have hs : (A ×ˢ A).card ≤ ((Icc (2*a) (2*b)) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn g
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy⟩ := mem_product.mp h
      have := hmin x hx
      have := hmin y hy
      have := hmax x hx
      have := hmax y hy
      simp only [g, mem_coe, mem_product, mem_univ, and_true, mem_Icc]
      omega
    · rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      obtain ⟨hu,hv⟩ := mem_product.mp huv
      simp only [g, Prod.mk.injEq, decide_eq_decide] at he
      rcases hA x hx u hu y hy v hv he.1 with h|h <;> simp only [Prod.mk.injEq] <;> omega
  simp only [card_product, card_univ, Fintype.card_bool, Nat.card_Icc] at hs
  rw [sq]
  omega

lemma scale_window {n D z r K : ℕ} (hn : 2 ≤ n) (hD : n^2 ≤ 4*D + 2)
    (hK : 0 < K) (hz : 0 < z) (hs : z*(2*K)^2 ≤ n^4) (hr : r*K ≤ n^2) :
    ∃ L : ℕ, 0 < L ∧ L*K ≤ 8*D ∧ r ≤ L ∧ z ≤ L^2 := by
  let L := n^2 / K
  have hK' : 2*K ≤ n^2 := by
    have hs' : (2*K)^2 ≤ (n^2)^2 := by
      rw [← pow_mul]
      exact (Nat.le_mul_of_pos_left _ hz).trans hs
    nlinarith
  have hL : 1 ≤ L := (Nat.le_div_iff_mul_le hK).mpr (by omega)
  have hupper : L*K ≤ n^2 := Nat.div_mul_le_self _ _
  have hD' : n^2 ≤ 8*D := by nlinarith
  refine ⟨L,hL,hupper.trans hD',(Nat.le_div_iff_mul_le hK).mpr hr,?_⟩
  have hlo : n^2 ≤ L*(2*K) := by
    have hlt : n^2 < (L+1)*K := (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self _)
    have := Nat.mul_le_mul_right K hL
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*K)^2 by positivity)
  rw [← mul_pow]
  exact hs.trans (by rw [show 4 = 2*2 by decide, pow_mul]; exact Nat.pow_le_pow_left hlo _)


/-- The ambient set T may contain further marks that are not in the progression,
and the measured set A can omit marks of either kind. -/
theorem progression_bound {A T B : Finset ℕ} {d r c q : ℕ}
    (hAT : A ⊆ T) (hT : IsSidon (T : Set ℕ)) (hB : B ⊆ T)
    (hn : 2 ≤ A.card) (hc : 0 < c) (hk : A.card ≤ c*B.card)
    (hp : inProgression B d r) (hd : 0 < d)
    (hsize : T.card * B.card^2 * d * (2*(8*2^q))^2 ≤ A.card^4)
    (hr : r * (8*2^q) ≤ A.card^2) :
    (q : ℝ) / (36 * (c : ℝ)^2) ≤ meanGap A := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hA : IsSidon (A : Set ℕ) := by
    intro x hx y hy z hz w hw
    exact hT x (hAT hx) y (hAT hy) z (hAT hz) w (hAT hw)
  have hD := sidon_span (a := A.min' ha) (b := A.max' ha) hA (fun x hx => A.min'_le x hx) (fun x hx => A.le_max' x hx)
  have hT' : 0 < T.card := lt_of_lt_of_le ha.card_pos (card_le_card hAT)
  have hB' : 0 < B.card := by
    by_contra! h
    rw [show B.card = 0 by omega, mul_zero] at hk
    omega
  obtain ⟨L,hL,hup,hlo,hsmall⟩ :=
    scale_window (K := 8*2^q) (z := T.card*B.card^2*d) hn hD (by positivity) (by positivity) hsize hr
  refine core_bound (A.min'_mem ha) (A.max'_mem ha) (fun x hx => A.min'_le x hx) hL hc ?_ ?_
  · intro j hj
    have h1 := Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide : 0 < 2) hj.le)
    have h2 : 8*(L*2^q) ≤ 8*(A.max' ha - A.min' ha) := by
      rwa [show 8*(L*2^q) = L*(8*2^q) by ring]
    have := A.min'_le _ (A.max'_mem ha)
    omega
  · intro j _
    have hle : L ≤ L*2^j := Nat.le_mul_of_pos_right _ (by positivity)
    exact progression_core hAT hT hB hk hp hd (hlo.trans hle) (hL.trans_le hle)
      (hsmall.trans (Nat.pow_le_pow_left hle 2))

/-- Divergence when comparable-size subsets lie in progressions of bounded step
and a vanishing relative excess of sites. -/
theorem progression_tendsto (A : ℕ → Finset ℕ) (c D : ℕ) (hc : 0 < c)
    (hcard : Tendsto (fun n => (A n).card) atTop atTop)
    (h : ∀ K : ℕ, ∀ᶠ n in atTop, ∃ (B : Finset ℕ) (d r : ℕ),
      IsSidon (A n : Set ℕ) ∧ B ⊆ A n ∧ (A n).card ≤ c*B.card ∧
      inProgression B d r ∧ 0 < d ∧ d ≤ D ∧ r*K ≤ (A n).card^2) :
    Tendsto (fun n => meanGap (A n)) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨q,hq⟩ := exists_nat_gt (M * (36 * (c : ℝ)^2))
  let K := 8*2^q
  filter_upwards [h K, tendsto_atTop.mp hcard 2, tendsto_atTop.mp hcard (D*(2*K)^2)]
    with n hn hn' hd'
  obtain ⟨B,d,r,hA,hB,hk,hp,hd,hD,hr⟩ := hn
  have hs : (A n).card * B.card^2 * d * (2*K)^2 ≤ (A n).card^4 := by
    rw [mul_assoc _ d]
    calc
      _ ≤ (A n).card * (A n).card^2 * (A n).card :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card hB) 2))
          ((Nat.mul_le_mul_right _ hD).trans hd')
      _ = _ := by ring
  exact ((le_div_iff₀ (by positivity : 0 < 36 * (c : ℝ)^2)).mpr hq.le).trans
    (progression_bound (Subset.refl _) hA hB hn' hc hk hp hd hs hr)

/- Mixed sumsets and the dyadic criterion. -/

lemma sidon_pairs {C : Finset ℕ} (hC : IsSidon (C : Set ℕ)) :
    C.card^2 ≤ 2*(C+C).card := by
  let g (xy : ℕ × ℕ) := (xy.1+xy.2, decide (xy.1 ≤ xy.2))
  have hs : (C ×ˢ C).card ≤ ((C+C) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn g
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy⟩ := mem_product.mp h
      exact mem_product.mpr ⟨mem_add.mpr ⟨x,hx,y,hy,rfl⟩,mem_univ _⟩
    · rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      obtain ⟨hu,hv⟩ := mem_product.mp huv
      simp only [g, Prod.mk.injEq, decide_eq_decide] at he
      rcases hC x hx u hu y hy v hv he.1 with h|h <;> simp only [Prod.mk.injEq] <;> omega
  simp only [card_product, card_univ, Fintype.card_bool] at hs
  rw [sq, mul_comm 2]
  exact hs

lemma bin_shifts {V B : Finset ℕ} {a L P m : ℕ}
    (hL : 0 < L) (hp : 0 < P) (hv : ∀ v ∈ V, a ≤ v ∧ v < a + P*L)
    (hsize : P*m ≤ V.card) :
    ∃ U : Finset ℕ, m ≤ U.card ∧ (∀ u ∈ U, u < L) ∧ (B+U).card ≤ (B+V).card := by
  let f (v : ℕ) := (v-a)/L
  have hf : ∀ v ∈ V, f v ∈ range P := by
    intro v h
    obtain ⟨h1,h2⟩ := hv v h
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr (by omega))
  obtain ⟨y,_,hy⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hf
    (nonempty_range_iff.mpr (by omega)) (n := m) (by rwa [card_range])
  let W := V.filter (fun v => f v = y)
  let t := a + L*y
  let U := W.image (· - t)
  have he (v : ℕ) (h : v ∈ W) : t ≤ v ∧ v-t < L := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    have := (hv _ h1).1
    have h3 := Nat.mod_add_div (v-a) L
    change (v-a)/L = y at h2
    rw [h2] at h3
    have h4 := Nat.mod_lt (v-a) hL
    unfold t
    omega
  have hcard : U.card = W.card := by
    apply card_image_of_injOn
    intro v h w h' heq
    have := he v h
    have := he w h'
    dsimp at heq
    omega
  refine ⟨U, by rw [hcard]; exact hy, ?_, ?_⟩
  · intro u hu
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hu
    exact (he v hv').2
  · apply card_le_card_of_injOn (· + t)
    · intro z hz
      obtain ⟨b,hb,u,hu,rfl⟩ := mem_add.mp hz
      obtain ⟨v,hv',rfl⟩ := mem_image.mp hu
      have := he v hv'
      exact mem_add.mpr ⟨b,hb,v,(mem_filter.mp hv').1,by dsimp; omega⟩
    · intro x _ y _ hxy
      exact Nat.add_right_cancel hxy

/-- A set of shifts with small sumset expansion. -/
theorem expansion_bound {A B V : Finset ℕ} {c q a b r : ℕ}
    (hA : IsSidon (A : Set ℕ)) (hB : B ⊆ A)
    (ha : a ∈ A) (hb : b ∈ A) (hmin : ∀ x ∈ A, a ≤ x) (hmax : ∀ x ∈ A, x ≤ b)
    (hn : 8*2^q ≤ A.card) (hc : 0 < c) (hk : A.card ≤ c*B.card)
    (hv : ∀ v ∈ V, 2*a ≤ v ∧ v ≤ 2*b)
    (hm : (4*2^q+1)*(16*2^q*A.card) ≤ V.card)
    (hQ : (B+V).card ≤ B.card^2 + r) (hr : r*(8*2^q) ≤ A.card^2) :
    (q : ℝ) / (36*(c : ℝ)^2) ≤ meanGap A := by
  let K := 2^q
  let D := b-a
  let L := D/K
  have hK : 0 < K := by unfold K; positivity
  change 8*K ≤ A.card at hn
  have hD : A.card^2 ≤ 4*D+2 := sidon_span hA hmin hmax
  have hKD : K ≤ D := by nlinarith
  have hL : 0 < L := (Nat.le_div_iff_mul_le hK).mpr (by simpa using hKD)
  have hDL : L*K ≤ D := Nat.div_mul_le_self _ _
  have hLD : D ≤ 2*K*L := by
    have h1 := (Nat.div_lt_iff_lt_mul hK).mp (show D/K < L+1 from Nat.lt_succ_self _)
    have h2 := Nat.mul_le_mul_right K (show 1 ≤ L from hL)
    nlinarith
  have hn2 : A.card^2 ≤ 16*K*L := by nlinarith
  have hv' : ∀ v ∈ V, 2*a ≤ v ∧ v < 2*a+(4*K+1)*L := by
    intro v h
    obtain ⟨hl,hu⟩ := hv v h
    have he : b = a+D := by unfold D; omega
    exact ⟨hl, by nlinarith⟩
  obtain ⟨U,hu,hU,hUV⟩ := bin_shifts (B := B) hL (by positivity : 0 < 4*K+1) hv'
    (m := 16*K*A.card) hm
  have hpos : 0 < A.card := card_pos.mpr ⟨a,ha⟩
  have hne : U.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hu)
  have hmass : A.card*B.card^2 ≤ U.card*L := by
    calc
      _ ≤ A.card * A.card^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card hB) _)
      _ ≤ A.card * (16*K*L) := Nat.mul_le_mul_left _ hn2
      _ = 16*K*A.card*L := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hu
  have hr' : r ≤ 2*L := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 8*K by positivity)
    exact (hr.trans hn2).trans_eq (by ring)
  refine core_bound ha hb hmin hL hc ?_ ?_
  · intro j hj
    have h1 := Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide : 0 < 2) hj.le)
    have := hmin b hb
    change L*K ≤ b-a at hDL
    change L*2^j ≤ L*K at h1
    omega
  · intro j _
    have hle : L ≤ L*2^j := Nat.le_mul_of_pos_right _ (by positivity)
    refine ⟨A,B,U,Subset.refl _,hA,hB,hk,hne,fun u h => (hU u h).trans_le hle,
      hmass.trans (Nat.mul_le_mul_left _ hle),?_⟩
    exact hUV.trans (hQ.trans (by omega))

/-- A small mixed triple sumset is sufficient. The two subsets can overlap. -/
theorem mixed_bound {A B C : Finset ℕ} {c q r : ℕ}
    (hA : IsSidon (A : Set ℕ)) (hB : B ⊆ A) (hC : C ⊆ A)
    (hn : 8*2^q ≤ A.card) (hc : 0 < c) (hk : A.card ≤ c*B.card)
    (hm : 32*2^q*(4*2^q+1)*A.card ≤ C.card^2)
    (hQ : (B+C+C).card ≤ B.card^2 + r) (hr : r*(8*2^q) ≤ A.card^2) :
    (q : ℝ) / (36*(c : ℝ)^2) ≤ meanGap A := by
  have ha : A.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hn)
  have hC' : IsSidon (C : Set ℕ) := by
    intro x hx y hy z hz w hw
    exact hA x (hC hx) y (hC hy) z (hC hz) w (hC hw)
  rw [add_assoc] at hQ
  refine expansion_bound hA hB (A.min'_mem ha) (A.max'_mem ha) (fun x hx => A.min'_le x hx)
    (fun x hx => A.le_max' x hx) hn hc hk ?_ ?_ hQ hr
  · intro v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hv
    have := A.min'_le x (hC hx)
    have := A.min'_le y (hC hy)
    have := A.le_max' x (hC hx)
    have := A.le_max' y (hC hy)
    omega
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    exact le_trans (le_of_eq (by ring)) (hm.trans (sidon_pairs hC'))

/-- For each fixed K one may choose different subsets. In particular this
applies if |C|² / |A| diverges and the positive part of |B+C+C| − |B|²
is negligible compared with |A|². -/
theorem mixed_tendsto (A : ℕ → Finset ℕ) (c : ℕ) (hc : 0 < c)
    (hcard : Tendsto (fun n => (A n).card) atTop atTop)
    (h : ∀ K : ℕ, ∀ᶠ n in atTop, ∃ (B C : Finset ℕ) (r : ℕ),
      IsSidon (A n : Set ℕ) ∧ B ⊆ A n ∧ C ⊆ A n ∧ (A n).card ≤ c*B.card ∧
      K*(A n).card ≤ C.card^2 ∧ (B+C+C).card ≤ B.card^2+r ∧ r*K ≤ (A n).card^2) :
    Tendsto (fun n => meanGap (A n)) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨q,hq⟩ := exists_nat_gt (M * (36 * (c : ℝ)^2))
  let K := 32*2^q*(4*2^q+1)
  have hK : 8*2^q ≤ K := (Nat.mul_le_mul_right (2^q) (by decide : 8 ≤ 32)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  filter_upwards [h K,tendsto_atTop.mp hcard (8*2^q)] with n h' hn
  obtain ⟨B,C,r,hA,hB,hC,hk,hm,hQ,hr⟩ := h'
  exact ((le_div_iff₀ (by positivity : 0 < 36 * (c : ℝ)^2)).mpr hq.le).trans
    (mixed_bound hA hB hC hn hc hk hm hQ ((Nat.mul_le_mul_left r hK).trans hr))

/- A bounded-rank progression core. -/

/-- A core in the image of a box. The coordinates chosen for each
mark need not be unique, and the generators need not be independent. -/
def inBox (B : Finset ℕ) (s r : ℕ) : Prop :=
  ∃ (x : ℕ) (w d : Fin s → ℕ) (v : ℕ → Fin s → ℕ), (∀ i, 0 < w i) ∧
    (∏ i, w i) ≤ B.card^2+r ∧ ∀ b ∈ B, (∀ i, v b i < w i) ∧
      b = x + ∑ i, v b i * d i

theorem box_cluster {B : Finset ℕ} {s r R : ℕ} (hB : B.Nonempty)
    (hbox : inBox B s r) (hR : 0 < R) :
    ∃ C ⊆ B, B.card ≤ C.card*R^s ∧
      (B+C+C).card * R^s ≤ (B.card^2+r)*(R+2)^s := by
  obtain ⟨x,w,d,v,hw,hvol,hv⟩ := hbox
  let t (i : Fin s) := (w i - 1)/R + 1
  have ht (i : Fin s) : 0 < t i := Nat.succ_pos _
  let f (b : ℕ) (i : Fin s) : Fin R := ⟨v b i / t i % R, Nat.mod_lt _ hR⟩
  have hf : ∀ b ∈ B, f b ∈ (univ : Finset (Fin s → Fin R)) := fun _ _ => mem_univ _
  have hn : (univ : Finset (Fin s → Fin R)).card * ((B.card-1)/R^s) < B.card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.mul_div_le _ _) (Nat.sub_lt hB.card_pos (by decide))
  obtain ⟨y,_,hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hn
  let C := B.filter (fun b => f b = y)
  have hc : C ⊆ B := filter_subset _ _
  let l (i : Fin s) := t i * (y i).val
  let W (i : Fin s) := w i + 2*((w i-1)/R)
  have cell (b : ℕ) (hb : b ∈ C) (i : Fin s) :
      l i ≤ v b i ∧ v b i < l i + t i := by
    have hu := (hv b (hc hb)).1 i
    have h1 : v b i / t i < R := by
      apply (Nat.div_lt_iff_lt_mul (ht i)).mpr
      rw [mul_comm R]
      exact lt_of_le_of_lt (show v b i ≤ w i-1 by omega)
        ((Nat.div_lt_iff_lt_mul hR).mp (Nat.lt_succ_self _))
    have h2 : (y i).val = v b i / t i := by
      have he : f b = y := (mem_filter.mp hb).2
      rw [← he]
      exact Nat.mod_eq_of_lt h1
    unfold l
    rw [h2]
    have := Nat.mod_add_div (v b i) (t i)
    have := Nat.mod_lt (v b i) (ht i)
    omega
  have hcount : (B+C+C).card ≤ ∏ i, W i := by
    let evalBox (z : ∀ i, Fin (W i)) := 3*x + ∑ i, ((z i).val + 2*l i) * d i
    have hsub : B+C+C ⊆ univ.image evalBox := by
      intro b hb
      obtain ⟨ab,hab,e,he,rfl⟩ := mem_add.mp hb
      obtain ⟨a,ha,c,hc',rfl⟩ := mem_add.mp hab
      have hi (i : Fin s) : v a i+v c i+v e i-2*l i < W i := by
        have h1 := (hv a ha).1 i
        have h2 := cell c hc' i
        have h3 := cell e he i
        unfold t at h2 h3
        unfold W
        omega
      let z (i : Fin s) : Fin (W i) := ⟨_,hi i⟩
      refine mem_image.mpr ⟨z,mem_univ _,?_⟩
      have eq : evalBox z = 3*x + ∑ i, (v a i*d i+v c i*d i+v e i*d i) := by
        unfold evalBox
        congr 1
        apply sum_congr rfl
        intro i _
        have h2 := (cell c hc' i).1
        have h3 := (cell e he i).1
        have hz : (z i).val + 2*l i = v a i + v c i + v e i := by dsimp [z]; omega
        rw [hz, add_mul, add_mul]
      rw [eq, sum_add_distrib, sum_add_distrib]
      linarith only [(hv a ha).2, (hv c (hc hc')).2, (hv e (hc he)).2]
    apply (card_le_card hsub).trans
    apply card_image_le.trans
    simp [Fintype.card_pi]
  refine ⟨C,hc,?_,?_⟩
  · have := (Nat.div_lt_iff_lt_mul (show 0 < R^s by positivity)).mp hy
    change B.card-1 < C.card*R^s at this
    omega
  · have hi : ∀ i : Fin s, W i * R ≤ w i * (R+2) := by
      intro i
      unfold W
      have := (Nat.div_mul_le_self (w i-1) R).trans (Nat.sub_le _ _)
      linarith
    have hprod := prod_le_prod (s := univ) (fun i _ => hi i)
    simp only [prod_mul_distrib, Fin.prod_const] at hprod
    exact (Nat.mul_le_mul_right _ hcount).trans
      (hprod.trans (Nat.mul_le_mul_right _ hvol))

private lemma box_factor (s R : ℕ) (hR : 2 ≤ R) :
    R*(R+2)^s ≤ (R+2*3^s)*R^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ← mul_assoc, pow_succ R, pow_succ 3]
    apply (Nat.mul_le_mul_right _ ih).trans
    have ha : 1 ≤ 3^s := Nat.pow_pos (by decide)
    have h1 := Nat.mul_le_mul_left R ha
    have h2 := Nat.mul_le_mul_right (3^s) hR
    have he : (R+2*3^s)*(R+2) ≤ (R+2*(3^s*3))*R := by linarith
    calc
      _ = (R+2*3^s)*(R+2)*R^s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ he
      _ = _ := by ring

private lemma box_excess {n k t r J s : ℕ} (hj : 0 < J) (hk : k ≤ n)
    (hr : r*(4*J) ≤ n^2)
    (h : t*(4*J*(2*3^s))^s ≤ (k^2+r)*(4*J*(2*3^s)+2)^s) :
    (t-k^2)*J ≤ n^2 := by
  let a := 2*3^s
  let R := 4*J*a
  have ha : 0 < a := by unfold a; positivity
  have hR : 2 ≤ R := (show 2 ≤ 4*J by omega).trans (Nat.le_mul_of_pos_right _ ha)
  have he : 4*J*t ≤ (k^2+r)*(4*J+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a*R^s by positivity)
    calc
      _ = R*(t*R^s) := by unfold R; ring
      _ ≤ R*((k^2+r)*(R+2)^s) := Nat.mul_le_mul_left _ h
      _ = (k^2+r)*(R*(R+2)^s) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (box_factor s R hR)
      _ = _ := by unfold R a; ring
  have h1 := Nat.pow_le_pow_left hk 2
  have h2 := Nat.le_mul_of_pos_right r (show 0 < 4*J by positivity)
  rw [Nat.mul_sub_right_distrib]
  exact Nat.sub_le_iff_le_add.mpr (by linarith)

theorem box_tendsto (A : ℕ → Finset ℕ) (c s : ℕ) (hc : 0 < c)
    (hcard : Tendsto (fun n => (A n).card) atTop atTop)
    (h : ∀ K : ℕ, ∀ᶠ n in atTop, ∃ (B : Finset ℕ) (r : ℕ),
      IsSidon (A n : Set ℕ) ∧ B ⊆ A n ∧ (A n).card ≤ c*B.card ∧
      inBox B s r ∧ r*K ≤ (A n).card^2) :
    Tendsto (fun n => meanGap (A n)) atTop atTop := by
  apply mixed_tendsto A c hc hcard
  intro K
  let J := K+1
  let R := 4*J*(2*3^s)
  have hj : 0 < J := Nat.succ_pos _
  have hR : 0 < R := by unfold R; positivity
  filter_upwards [h (4*J), tendsto_atTop.mp hcard 1,
    tendsto_atTop.mp hcard (K*(c*R^s)^2)] with n hn hn' hlarge
  obtain ⟨B,r,hA,hB,hk,hbox,hr⟩ := hn
  have hB' : B.Nonempty := by
    apply card_pos.mp
    by_contra! hzero
    rw [show B.card = 0 by omega, mul_zero] at hk
    omega
  obtain ⟨C,hC,hCC,htr⟩ := box_cluster hB' hbox hR
  have he := box_excess (s := s) hj (card_le_card hB) hr htr
  refine ⟨B,C,(B+C+C).card-B.card^2,hA,hB,Subset.trans hC hB,hk,?_,by omega,
    (Nat.mul_le_mul_left _ (Nat.le_succ K)).trans he⟩
  have hh : (A n).card ≤ (c*R^s)*C.card := hk.trans
    ((Nat.mul_le_mul_left _ hCC).trans_eq (by ring))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (c*R^s)^2 by positivity)
  calc
    _ = (K*(c*R^s)^2)*(A n).card := by ring
    _ ≤ (A n).card^2 := by rw [sq (A n).card]; exact Nat.mul_le_mul_right _ hlarge
    _ ≤ _ := Nat.pow_le_pow_left hh 2
    _ = _ := by ring

/- Missing differences in a pair of separated sets of shifts. -/

def shiftDefect (A U V : Finset ℕ) : ℕ :=
  ∑ u ∈ U, (V.filter fun v => ∀ x ∈ A, x+(v-u) ∉ A).card

private lemma zero_away {A U : Finset ℕ} {x : ℕ} (h : x ∉ A+U) : wt A U x = 0 := by
  apply sum_eq_zero
  intro u hu
  exact ite_eq_right (fun hx => h (shift_sub (Subset.refl A) hu hx))

private lemma extended_energy {A U X : Finset ℕ} (hA : IsSidon (A : Set ℕ))
    (hX : A+U ⊆ X) :
    ∑ x ∈ X, wt A U x ^ 2 ≤ U.card * ((A.card : ℝ) + U.card) := by
  rw [← sum_subset hX]
  · exact energy hA U
  · intro x _ h
    rw [zero_away h]
    norm_num

private lemma overlap {A U V X : Finset ℕ} (hX : A+U ⊆ X)
    (h : ∀ u ∈ U, ∀ v ∈ V, u ≤ v) :
    (U.card : ℝ)*V.card - shiftDefect A U V ≤ ∑ x ∈ X, wt A U x * wt A V x := by
  have prod (u v x : ℕ) :
      ind (shift A u) x * ind (shift A v) x = ind (shift A u ∩ shift A v) x := by
    simp [ind, mem_inter]; split_ifs <;> simp_all
  simp only [wt, sum_mul]
  simp only [mul_sum, prod]
  rw [sum_comm]
  unfold shiftDefect
  push_cast
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  apply sum_le_sum
  intro u hu
  rw [sum_comm, ← sum_boole, show (V.card : ℝ) = ∑ _v ∈ V, (1:ℝ) by simp, ← sum_sub_distrib]
  apply sum_le_sum
  intro v hv
  rw [sum_ind (Subset.trans inter_subset_left (Subset.trans (shift_sub (Subset.refl A) hu) hX))]
  split_ifs with hmiss
  · simp
  · push Not at hmiss
    obtain ⟨x,hx,hx'⟩ := hmiss
    have := h u hu v hv
    have ht : (shift A u ∩ shift A v).Nonempty :=
      ⟨x+v, mem_inter.mpr ⟨mem_image.mpr ⟨_,hx',by omega⟩, mem_image.mpr ⟨_,hx,rfl⟩⟩⟩
    simpa using (show (1:ℝ) ≤ (shift A u ∩ shift A v).card by exact_mod_cast ht.card_pos)

private lemma two_energy {A U V X : Finset ℕ} (hA : IsSidon (A : Set ℕ))
    (hu : A+U ⊆ X) (hv : A+V ⊆ X) (he : V.card = U.card)
    (h : ∀ u ∈ U, ∀ v ∈ V, u ≤ v) :
    ∑ x ∈ X, (wt A U x - wt A V x)^2 ≤ 2*((U.card : ℝ)*A.card + shiftDefect A U V) := by
  have h1 := extended_energy hA hu
  have h2 := extended_energy hA hv
  have h3 := overlap hu h
  rw [he] at h2 h3
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith only [h1,h2,h3]

theorem separated_bound {A U V : Finset ℕ} {a L : ℕ} (hA : IsSidon (A : Set ℕ))
    (hmin : ∀ x ∈ A, a ≤ x) (hU : ∀ u ∈ U, u < L) (hV : ∀ v ∈ V, 3*L ≤ v)
    (he : V.card = U.card) :
    ((U.card : ℝ)*(edgeSet A a L).card)^2 ≤
      6*L*((U.card : ℝ)*A.card + shiftDefect A U V) := by
  let R := edgeSet A a L + U
  let X := (A+U) ∪ (A+V)
  have hu : A+U ⊆ X := subset_union_left
  have he' : edgeSet A a L ⊆ A := filter_subset _ _
  have sub : R ⊆ A+U := by
    intro x hx
    obtain ⟨y,hy,u,hu',rfl⟩ := mem_add.mp hx
    exact mem_add.mpr ⟨_,he' hy,_,hu',rfl⟩
  have strip : R ⊆ Ico a (a+3*L) := by
    intro x hx
    obtain ⟨y,hy,u,hu',rfl⟩ := mem_add.mp hx
    have := hmin y (he' hy)
    have := (mem_filter.mp hy).2
    have := hU u hu'
    exact mem_Ico.mpr (by omega)
  have hcard : (R.card : ℝ) ≤ 3*L := by
    exact_mod_cast (card_le_card strip).trans (show (Ico a (a+3*L)).card ≤ 3*L by
      rw [Nat.card_Ico]; omega)
  have hsum : (U.card : ℝ)*(edgeSet A a L).card ≤ ∑ x ∈ R, (wt A U x-wt A V x) := by
    apply (captured he' U).trans
    rw [← sum_subset sub]
    · apply sum_le_sum
      intro x hx
      have hh : x ∉ A+V := by
        intro hx'
        obtain ⟨y,hy,v,hv,rfl⟩ := mem_add.mp hx'
        have := hmin y hy
        have := hV v hv
        have := (mem_Ico.mp (strip hx)).2
        omega
      simp only [ind, ite_eq_left (show x ∈ edgeSet A a L+U from hx), mul_one, zero_away hh, sub_zero]
      exact le_rfl
    · intro x _ hx
      simp [ind, show x ∉ edgeSet A a L+U from hx]
  have hcs := sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ)) (fun x => wt A U x-wt A V x)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hen := two_energy hA hu (show A+V ⊆ X from subset_union_right) he
    (by intro u hu v hv; have := hU u hu; have := hV v hv; omega)
  apply (pow_le_pow_left₀ (by positivity) hsum 2).trans
  apply hcs.trans
  apply (mul_le_mul hcard ((sum_le_sum_of_subset_of_nonneg (Subset.trans sub hu)
    (fun _ _ _ => sq_nonneg _)).trans hen) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

/-- Number of missing differences in the half-open interval [z,z+2L). -/
def holes (A : Finset ℕ) (z L : ℕ) : ℕ :=
  ((Ico z (z+2*L)).filter fun d => ∀ x ∈ A, x+d ∉ A).card

theorem holes_edge {A : Finset ℕ} {a L z : ℕ} (hA : IsSidon (A : Set ℕ))
    (hmin : ∀ x ∈ A, a ≤ x) (hL : 0 < L) (hz : 2*L ≤ z) :
    ((edgeSet A a L).card : ℝ)^2 ≤ 6*(A.card + (holes A z L : ℝ)) := by
  let V := Ico (z+L) (z+2*L)
  have he : V.card = (range L).card := by
    unfold V
    rw [Nat.card_Ico, card_range]
    omega
  have hh : shiftDefect A (range L) V ≤ L*holes A z L := by
    refine le_trans ?_ (show ∑ _u ∈ range L, holes A z L = L*holes A z L by simp).le
    apply sum_le_sum
    intro u hu
    have := mem_range.mp hu
    apply card_le_card_of_injOn (· - u)
    · intro v hv
      obtain ⟨hv',h⟩ := mem_filter.mp hv
      have := mem_Ico.mp hv'
      exact mem_filter.mpr ⟨mem_Ico.mpr (by dsimp; omega),h⟩
    · intro v hv w hw h
      have := mem_Ico.mp (mem_filter.mp hv).1
      have := mem_Ico.mp (mem_filter.mp hw).1
      dsimp at h
      omega
  have hs := separated_bound hA hmin (fun _ h => mem_range.mp h)
    (fun v hv => by have := mem_Ico.mp (show v ∈ V from hv); omega) he
  rw [card_range] at hs
  have hh' : (shiftDefect A (range L) V : ℝ) ≤ L*(holes A z L : ℝ) := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (L : ℝ)^2 by positivity)
  linarith only [hs,mul_le_mul_of_nonneg_left hh' (show (0:ℝ) ≤ L by positivity)]

noncomputable def holeCharge (A : Finset ℕ) (z L : ℕ) : ℝ :=
  (L : ℝ)^2 / (6 * (A.card + (holes A z L : ℝ)))

theorem holes_cost {A : Finset ℕ} {a b L q : ℕ} (hA : IsSidon (A : Set ℕ))
    (ha : a ∈ A) (hb : b ∈ A) (hmin : ∀ x ∈ A, a ≤ x) (hL : 0 < L)
    (hd : ∀ j < q, a + L*2^j ≤ b) (z : ℕ → ℕ) (hz : ∀ j < q, 2*(L*2^j) ≤ z j) :
    ∑ j ∈ range q, holeCharge A (z j) (L*2^j) ≤ cost (A+A) := by
  let p (j : ℕ) := 2*a + L*2^j
  have hp : Monotone p := by
    intro i j hij
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij)) _
  apply le_trans _ (disjoint_charge (A+A) p hp q)
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have he : p (j+1) = 2*a+2*(L*2^j) := by unfold p; ring
  have hpos : 0 < A.card := card_pos.mpr ⟨a,ha⟩
  have hs := holes_edge hA hmin (by positivity) (hz j hj')
  rw [he, holeCharge, div_le_iff₀ (by positivity), mul_comm _ (6 * _)]
  exact (clip_charge ha hb hmin (hd j hj')).trans
    (mul_le_mul_of_nonneg_right hs (by positivity))

theorem holes_bound {A : Finset ℕ} {a b L q : ℕ} (hA : IsSidon (A : Set ℕ))
    (ha : a ∈ A) (hb : b ∈ A) (hmin : ∀ x ∈ A, a ≤ x) (hL : 0 < L)
    (hd : ∀ j < q, a + L*2^j ≤ b) (z : ℕ → ℕ) (hz : ∀ j < q, 2*(L*2^j) ≤ z j) :
    (∑ j ∈ range q, holeCharge A (z j) (L*2^j)) / (A.card : ℝ)^2 ≤ meanGap A := by
  have hpos : 0 < A.card := card_pos.mpr ⟨a,ha⟩
  have ht : 0 < (A+A).card :=
    card_pos.mpr ⟨_,mem_add.mpr ⟨a,ha,a,ha,rfl⟩⟩
  have hcard : ((A+A).card : ℝ) ≤ (A.card : ℝ)^2 := by rw [sq]; exact_mod_cast card_add_le
  unfold meanGap
  exact div_le_div₀ (by unfold cost; positivity) (holes_cost hA ha hb hmin hL hd z hz)
    (by positivity) hcard

theorem harmonic_bound {A : Finset ℕ} {a b L q c : ℕ} (hA : IsSidon (A : Set ℕ))
    (ha : a ∈ A) (hb : b ∈ A) (hmin : ∀ x ∈ A, a ≤ x) (hL : 0 < L)
    (hd : ∀ j < q, a + L*2^j ≤ b) (z : ℕ → ℕ) (hz : ∀ j < q, 2*(L*2^j) ≤ z j)
    (hc : 0 < c) (h : ∀ j < q, A.card^2*(A.card+holes A (z j) (L*2^j)) ≤
      c*(q-j)*(L*2^j)^2) :
    (∑ j ∈ range q, 1 / ((j : ℝ)+1)) / (6*c) ≤ meanGap A := by
  apply le_trans _ (holes_bound hA ha hb hmin hL hd z hz)
  rw [← sum_range_reflect (fun j => 1 / ((j : ℝ)+1)) q, sum_div, sum_div]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have hpos : 0 < A.card := card_pos.mpr ⟨a,ha⟩
  have he : (↑(q-j : ℕ) : ℝ) = ↑(q-1-j : ℕ) + (1:ℝ) := by
    exact_mod_cast (show q-j = q-1-j+1 by omega)
  have hh : (A.card : ℝ)^2*(A.card+ (holes A (z j) (L*2^j) : ℝ)) ≤
      c*(↑(q-j : ℕ) : ℝ)*(↑(L*2^j : ℕ) : ℝ)^2 := by exact_mod_cast h j hj'
  rw [he] at hh
  rw [holeCharge, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

theorem holes_tendsto (A : ℕ → Finset ℕ) (c : ℕ) (hc : 0 < c)
    (h : ∀ q : ℕ, ∀ᶠ n in atTop, ∃ (a b L : ℕ) (z : ℕ → ℕ),
      IsSidon (A n : Set ℕ) ∧ a ∈ A n ∧ b ∈ A n ∧ (∀ x ∈ A n, a ≤ x) ∧ 0 < L ∧
      (∀ j < q, a + L*2^j ≤ b) ∧ (∀ j < q, 2*(L*2^j) ≤ z j) ∧
      ∀ j < q, (A n).card^2*((A n).card+holes (A n) (z j) (L*2^j)) ≤ c*(q-j)*(L*2^j)^2) :
    Tendsto (fun n => meanGap (A n)) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨q,hq⟩ := (tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop
    (M*(6*(c : ℝ)))).exists
  filter_upwards [h q] with n hn
  obtain ⟨a,b,L,z,hA,ha,hb,hmin,hL,hd,hz,hh⟩ := hn
  exact ((le_div_iff₀ (by positivity : 0 < 6*(c : ℝ))).mpr hq).trans
    (harmonic_bound hA ha hb hmin hL hd z hz hc hh)

/- The subfamily still needed for a uniform lower bound. -/

/-- An arithmetic progression core as in the finite lower bound, possibly in
a larger Sidon set. -/
def APWitness (A : Finset ℕ) (c q : ℕ) : Prop :=
  ∃ (T B : Finset ℕ) (d r : ℕ), A ⊆ T ∧ IsSidon (T : Set ℕ) ∧ B ⊆ T ∧
    A.card ≤ c * B.card ∧ inProgression B d r ∧ 0 < d ∧
    T.card * B.card^2 * d * (2*(8*2^q))^2 ≤ A.card^4 ∧ r * (8*2^q) ≤ A.card^2

def MixedWitness (A : Finset ℕ) (c q : ℕ) : Prop :=
  ∃ (B C : Finset ℕ) (r : ℕ), B ⊆ A ∧ C ⊆ A ∧ 8*2^q ≤ A.card ∧
    A.card ≤ c*B.card ∧ 32*2^q*(4*2^q+1)*A.card ≤ C.card^2 ∧
    (B+C+C).card ≤ B.card^2+r ∧ r*(8*2^q) ≤ A.card^2

def HoleWitness (A : Finset ℕ) (M : ℕ) : Prop :=
  ∃ (a b L q : ℕ) (z : ℕ → ℕ), a ∈ A ∧ b ∈ A ∧ (∀ x ∈ A, a ≤ x) ∧ 0 < L ∧
    (∀ j < q, a + L*2^j ≤ b) ∧ (∀ j < q, 2*(L*2^j) ≤ z j) ∧
    (M : ℝ) ≤ (∑ j ∈ range q, holeCharge A (z j) (L*2^j)) / (A.card : ℝ)^2

/-- All pairs are close and none of the three certificates is available. -/
def remaining (A : Finset ℕ) (c M : ℕ) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, a ≤ b → 4*((b : ℝ)-a)^2 < (M : ℝ)*(A.card : ℝ)^4) ∧
  ¬ APWitness A c (36*c^2*M) ∧ ¬ MixedWitness A c (36*c^2*M) ∧ ¬ HoleWitness A M

theorem outside_remaining {A : Finset ℕ} {c M : ℕ} (hc : 0 < c) (hn : 2 ≤ A.card)
    (hA : IsSidon (A : Set ℕ)) (h : ¬remaining A c M) : (M : ℝ) ≤ meanGap A := by
  have htarget : (M : ℝ) ≤ ((↑(36*c^2*M : ℕ) : ℝ) / (36*(c : ℝ)^2)) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast
    exact le_of_eq (by ring)
  by_cases hh : HoleWitness A M
  · obtain ⟨a,b,L,q,z,ha,hb,hmin,hL,hd,hz,he⟩ := hh
    exact he.trans (holes_bound hA ha hb hmin hL hd z hz)
  by_cases hm : MixedWitness A c (36*c^2*M)
  · obtain ⟨B,C,r,hB,hC,hn',hk,hs,hQ,hr⟩ := hm
    exact htarget.trans (mixed_bound hA hB hC hn' hc hk hs hQ hr)
  by_cases hp : APWitness A c (36*c^2*M)
  · obtain ⟨T,B,d,r,hat,ht,hb,hk,hin,hd,hs,hr⟩ := hp
    exact htarget.trans (progression_bound hat ht hb hn hc hk hin hd hs hr)
  · have hdiam : ¬ (∀ a ∈ A, ∀ b ∈ A, a ≤ b →
        4*((b : ℝ)-a)^2 < (M : ℝ)*(A.card : ℝ)^4) := fun he => h ⟨he,hp,hm,hh⟩
    push Not at hdiam
    obtain ⟨a,ha,b,hb,hab,hwide⟩ := hdiam
    have ht : 0 < ((A+A).card : ℝ) := by
      exact_mod_cast card_pos.mpr (show (A+A).Nonempty from ⟨_,mem_add.mpr ⟨a,ha,a,ha,rfl⟩⟩)
    have hcard : ((A+A).card : ℝ) ≤ (A.card : ℝ)^2 := by rw [sq]; exact_mod_cast card_add_le
    unfold meanGap
    rw [le_div_iff₀ ht]
    apply le_of_mul_le_mul_left _ ht
    calc
      _ = (M : ℝ)*((A+A).card : ℝ)^2 := by ring
      _ ≤ (M : ℝ)*((A.card : ℝ)^2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hcard 2) (by positivity)
      _ = (M : ℝ)*(A.card : ℝ)^4 := by ring
      _ ≤ _ := hwide
      _ ≤ _ := diameter_bound ha hb hab

theorem nonempty_sidon (n : ℕ) :
    Nonempty {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)} := by
  induction n with
  | zero => exact ⟨∅, rfl, by simp [IsSidon]⟩
  | succ n ih =>
    obtain ⟨A,hA,hS⟩ := ih
    rcases A.eq_empty_or_nonempty with rfl | h
    · simp at hA
      exact ⟨{0}, by simp [← hA], by simp [IsSidon]⟩
    obtain ⟨m,hm,h'⟩ := Finset.IsSidon.exists_insert h hS
    refine ⟨A ∪ {m}, ?_, ?_⟩
    · rw [card_union_of_disjoint (disjoint_singleton_right.mpr hm), card_singleton, hA]
    · simpa only [coe_union, coe_singleton] using h'

noncomputable def lowerEnvelope (n : ℕ) :=
  ⨅ A : {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)}, meanGap A.val

def remainingGoal (c : ℕ) : Prop :=
  ∀ M : ℕ, ∀ᶠ n in atTop, ∀ A : Finset ℕ, A.card = n → IsSidon (A : Set ℕ) →
    remaining A c M → (M : ℝ) ≤ meanGap A

theorem reduction (c : ℕ) (hc : 0 < c) :
    Tendsto lowerEnvelope atTop atTop ↔ remainingGoal c := by
  constructor
  · intro h M
    filter_upwards [tendsto_atTop.mp h (M : ℝ)] with n hn
    intro A hn' hA _
    refine hn.trans (ciInf_le ?_ (⟨A,hn',hA⟩ : {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)}))
    refine ⟨0, ?_⟩
    rintro x ⟨S, rfl⟩
    unfold meanGap cost
    positivity
  · intro h
    apply tendsto_atTop.mpr
    intro m
    obtain ⟨M,hM⟩ := exists_nat_gt m
    filter_upwards [h M, eventually_ge_atTop 2] with n hn hn'
    have := nonempty_sidon n
    apply hM.le.trans
    unfold lowerEnvelope
    apply le_ciInf
    rintro ⟨A,hA,hS⟩
    by_cases hr : remaining A c M
    · exact hn A hA hS hr
    · exact outside_remaining (A := A) hc (by omega) hS hr

/- A small Sidon witness and the normalization of the mean. -/

theorem pair_witness : IsSidon (({0,1} : Finset ℕ) : Set ℕ) ∧
    meanGap {0,1} = 2/3 := by
  constructor
  · decide
  · let S : Finset ℕ := {0,1,2}
    have hs : ({0,1} : Finset ℕ) + {0,1} = S := by decide
    have hc : S.card = 3 := by decide
    have h01 := point_strict (by decide : 0 < 1) (show 1 < S.card by omega)
    have h12 := point_strict (by decide : 1 < 2) (show 2 < S.card by omega)
    have hl := point_mem (show 2 < S.card by omega)
    have hu := (show ∀ x ∈ S, x ≤ 2 by decide) _ hl
    have h0 : point S 0 = 0 := by omega
    have h1 : point S 1 = 1 := by omega
    have h2 : point S 2 = 2 := by omega
    unfold meanGap cost
    rw [hs, hc]
    norm_num [sum_range_succ, h0, h1, h2]

end Erdos153
