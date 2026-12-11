import Target
import Mathlib

open Filter Topology

private lemma fib_cassini (m : ℕ) :
    (Nat.fib (m + 1) : ℤ) ^ 2 - Nat.fib m * (Nat.fib (m + 2) : ℤ) =
      (-1 : ℤ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h₁ : (Nat.fib (m + 2) : ℤ) = Nat.fib m + (Nat.fib (m + 1) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := m))
    have h₂ : (Nat.fib (m + 1 + 2) : ℤ) =
        Nat.fib (m + 1) + (Nat.fib (m + 1 + 1) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := m + 1))
    change (Nat.fib (m + 2) : ℤ) ^ 2 -
      Nat.fib (m + 1) * (Nat.fib (m + 1 + 2) : ℤ) = _
    rw [h₂, pow_succ (-1 : ℤ) m, ← ih]
    change (Nat.fib (m + 2) : ℤ) ^ 2 -
      Nat.fib (m + 1) * ((Nat.fib (m + 1) : ℤ) + Nat.fib (m + 2)) = _
    rw [h₁]
    ring

private lemma fib_period (m k : ℕ) :
    (Nat.fib (4 * m + k) : ZMod (Nat.fib m)) = Nat.fib k := by
  let q := Nat.fib m
  have hmzero : (Nat.fib m : ZMod q) = 0 := ZMod.natCast_self _
  have hdbl : (Nat.fib (2 * m) : ZMod q) = 0 := by
    rw [Nat.fib_two_mul, Nat.cast_mul, hmzero, zero_mul]
  have hquad : (Nat.fib (4 * m) : ZMod q) = 0 := by
    rw [show 4 * m = 2 * (2 * m) by ring, Nat.fib_two_mul, Nat.cast_mul, hdbl, zero_mul]
  have hc := congrArg (Int.castRingHom (ZMod q)) (fib_cassini m)
  simp only [map_sub, map_pow, map_mul, map_neg, map_one, Int.coe_castRingHom,
    Int.cast_natCast, hmzero, zero_mul, sub_zero] at hc
  have hdbl' : (Nat.fib (2 * m + 1) : ZMod q) = (-1 : ZMod q) ^ m := by
    rw [Nat.fib_two_mul_add_one, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, hmzero]
    simpa using hc
  have hquad' : (Nat.fib (4 * m + 1) : ZMod q) = 1 := by
    rw [show 4 * m + 1 = 2 * (2 * m) + 1 by ring,
      Nat.fib_two_mul_add_one, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, hdbl, hdbl']
    rw [pow_right_comm]
    simp
  change (Nat.fib (4 * m + k) : ZMod q) = Nat.fib k
  induction k using Nat.twoStepInduction with
  | zero => simpa using hquad
  | one => simpa using hquad'
  | more k ih₀ ih₁ =>
    rw [← Nat.add_assoc, Nat.fib_add_two, Nat.fib_add_two,
      Nat.cast_add, Nat.cast_add, ih₀, Nat.add_assoc, ih₁]

private lemma fib_residue_reduction (m : ℕ) (hm : 0 < m) (k : ℕ) :
    (Nat.fib k : ZMod (Nat.fib m)) =
      (Nat.fib (k % (4 * m)) : ZMod (Nat.fib m)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hlt : k < 4 * m
    · rw [Nat.mod_eq_of_lt hlt]
    · have hstep : k = 4 * m + (k - 4 * m) := by omega
      calc
        _ = (Nat.fib (k - 4 * m) : ZMod (Nat.fib m)) := by
          nth_rw 1 [hstep]
          exact fib_period m _
        _ = _ := by
          rw [ih _ (by omega)]
          have heq : (k - 4 * m) % (4 * m) = k % (4 * m) := by
            conv_rhs => rw [hstep]
            simp
          rw [heq]

private lemma residue_growth_bound (m : ℕ) :
    (2 : ℕ) ^ m ≤ Nat.fib (2 * m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hr : Nat.fib (2 * (m + 1) + 1) =
        Nat.fib (2 * m + 1) + Nat.fib (2 * m + 1 + 1) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.fib_add_two]
    rw [hr, pow_succ]
    have hmono := Nat.fib_le_fib_succ (n := 2 * m + 1)
    omega

private lemma polynomial_lt_power (e : ℕ) :
    ∃ j : ℕ, 0 < j ∧ (12 * j) ^ e < 2 ^ j := by
  have hl : Tendsto (fun j : ℕ => (j : ℝ) ^ e / 2 ^ j) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt _ (by norm_num)
  have hc : 0 < 1 / (12 : ℝ) ^ e := by positivity
  have hf : ∀ᶠ j : ℕ in atTop, (j : ℝ) ^ e / 2 ^ j < 1 / (12 : ℝ) ^ e :=
    hl.eventually (gt_mem_nhds hc)
  obtain ⟨j, hj, he⟩ := ((eventually_gt_atTop (0 : ℕ)).and hf).exists
  refine ⟨j, hj, ?_⟩
  have h1 := (div_lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)
    (by positivity : 0 < (12 : ℝ) ^ e)).mp he
  have h2 : ((12 : ℝ) * j) ^ e < 2 ^ j := by
    rw [mul_pow, mul_comm]
    simpa using h1
  exact_mod_cast h2

private def residueSets (m : ℕ) : ℕ → Finset (ZMod (Nat.fib m))
  | 0 => (Finset.range (4 * m)).image (fun j => (Nat.fib j : ZMod (Nat.fib m)))
  | n + 1 => Finset.image₂ (fun a b => b - a) (residueSets m n) (residueSets m n)

private lemma residue_card_bound (m n : ℕ) :
    (residueSets m n).card ≤ (4 * m) ^ (2 ^ n) := by
  induction n with
  | zero =>
    simpa [residueSets] using
      (Finset.card_image_le (s := Finset.range (4 * m))
        (f := fun j => (Nat.fib j : ZMod (Nat.fib m))))
  | succ n ih =>
    apply (Finset.card_image₂_le _ _ _).trans
    calc
      _ ≤ (4 * m) ^ (2 ^ n) * (4 * m) ^ (2 ^ n) := Nat.mul_le_mul ih ih
      _ = _ := by rw [← pow_add, pow_succ]; congr 1; omega

private lemma difference_residue {A : Set ℤ} (hA : A ⊆ insert 0 hooshmandFibonacci)
    (m : ℕ) (hm : 0 < m) (n : ℕ) :
    ∀ z ∈ hooshmandIteratedDifference A n, (z : ZMod (Nat.fib m)) ∈ residueSets m n := by
  induction n with
  | zero =>
    intro z hz
    have hz' := hA hz
    have hex : ∃ j : ℕ, z = Nat.fib j := by
      rcases hz' with hzero | hpos
      · exact ⟨0, by simpa using hzero⟩
      · obtain ⟨j, rfl⟩ := hpos
        exact ⟨j + 1, rfl⟩
    obtain ⟨j, rfl⟩ := hex
    rw [Int.cast_natCast, fib_residue_reduction m hm j]
    exact Finset.mem_image.mpr ⟨j % (4 * m), Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
  | succ n ih =>
    rintro z ⟨a, ha, b, hb, rfl⟩
    rw [Int.cast_sub]
    exact Finset.mem_image₂.mpr ⟨a, ih a ha, b, ih b hb, rfl⟩

private lemma difference_ne_univ {A : Set ℤ} (hA : A ⊆ insert 0 hooshmandFibonacci) (n : ℕ) :
    hooshmandIteratedDifference A n ≠ Set.univ := by
  obtain ⟨j, hj, hbound⟩ := polynomial_lt_power (2 ^ n)
  let m := 2 * j + 1
  have hm : 0 < m := by omega
  let : NeZero (Nat.fib m) := ⟨(Nat.fib_pos.mpr hm).ne'⟩
  intro hall
  have hsurj : Finset.univ ⊆ residueSets m n := by
    intro a _
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    exact difference_residue hA m hm n z (hall.symm ▸ Set.mem_univ _)
  have hcard := Finset.card_le_card hsurj
  rw [Finset.card_univ, ZMod.card] at hcard
  have hpow : (4 * m) ^ (2 ^ n) ≤ (12 * j) ^ (2 ^ n) := Nat.pow_le_pow_left (by omega) _
  exact (not_lt_of_ge ((residue_growth_bound j).trans hcard))
    ((residue_card_bound m n).trans_lt (hpow.trans_lt hbound))

private lemma difference_zero (A : Set ℤ) (h : (1 : ℤ) ∈ A) :
    ∀ n : ℕ, 0 ∈ hooshmandIteratedDifference A (n + 1) := by
  intro n
  induction n with
  | zero => exact ⟨1, h, 1, h, sub_self _⟩
  | succ n ih => exact ⟨0, ih, 0, ih, sub_self _⟩

private lemma difference_subset_next (A : Set ℤ) (h : (1 : ℤ) ∈ A) (n : ℕ) :
    hooshmandIteratedDifference A (n + 1) ⊆ hooshmandIteratedDifference A (n + 2) := by
  intro z hz
  exact ⟨0, difference_zero A h n, z, hz, sub_zero _⟩

private lemma difference_union_univ (A : Set ℤ) (h1 : (1 : ℤ) ∈ A) (h2 : (2 : ℤ) ∈ A) :
    hooshmandDifferenceUnion A = Set.univ := by
  let D := hooshmandIteratedDifference A
  have hmono : Monotone (fun n => D (n + 1)) :=
    monotone_nat_of_le_succ (difference_subset_next A h1)
  have hsub {x y : ℤ} (hx : x ∈ hooshmandDifferenceUnion A)
      (hy : y ∈ hooshmandDifferenceUnion A) : x - y ∈ hooshmandDifferenceUnion A := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨max i j + 1, y, hmono (le_max_right i j) hj,
      x, hmono (le_max_left i j) hi, rfl⟩
  have h0 : (0 : ℤ) ∈ hooshmandDifferenceUnion A :=
    Set.mem_iUnion.mpr ⟨0, difference_zero A h1 0⟩
  have h1' : (1 : ℤ) ∈ hooshmandDifferenceUnion A :=
    Set.mem_iUnion.mpr ⟨0, 1, h1, 2, h2, by norm_num⟩
  have hnat (k : ℕ) : (k : ℤ) ∈ hooshmandDifferenceUnion A := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h := hsub ih (hsub h0 h1')
      simpa only [Int.natCast_succ, zero_sub, sub_neg_eq_add] using h
  apply Set.eq_univ_of_forall
  intro z
  cases z with
  | ofNat k => exact hnat k
  | negSucc k =>
    have h := hsub h0 (hnat (k + 1))
    simpa only [zero_sub, Int.negSucc_eq, Int.natCast_succ] using h

private lemma difference_ne_next {A : Set ℤ} (hA : A ⊆ insert 0 hooshmandFibonacci)
    (h1 : (1 : ℤ) ∈ A) (h2 : (2 : ℤ) ∈ A) (n : ℕ) :
    hooshmandIteratedDifference A n ≠ hooshmandIteratedDifference A (n + 1) := by
  intro hstable
  let D := hooshmandIteratedDifference A
  have hrepeat (i : ℕ) : D (n + i) = D n := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change {z | ∃ a ∈ D (n + i), ∃ b ∈ D (n + i), b - a = z} = D n
      rw [ih]
      exact hstable.symm
  have hmono : Monotone (fun i => D (i + 1)) :=
    monotone_nat_of_le_succ (difference_subset_next A h1)
  have huniv : D (n + 1) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    have hz : z ∈ hooshmandDifferenceUnion A :=
      (difference_union_univ A h1 h2).symm ▸ Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    have hj := hmono (Nat.le_add_left i n) hi
    change z ∈ D (n + i + 1) at hj
    rw [Nat.add_assoc, hrepeat (i + 1)] at hj
    change z ∈ hooshmandIteratedDifference A n at hj
    change z ∈ hooshmandIteratedDifference A (n + 1)
    rwa [← hstable]
  exact difference_ne_univ hA (n + 1) huniv

theorem wishpool_solution : wishpool_target_prop := by
  have h1 : (1 : ℤ) ∈ hooshmandFibonacci := ⟨0, by decide⟩
  have h2 : (2 : ℤ) ∈ hooshmandFibonacci := ⟨2, by decide⟩
  have hF : hooshmandFibonacci ⊆ insert 0 hooshmandFibonacci := Set.subset_insert _ _
  exact ⟨difference_ne_next hF h1 h2,
    difference_union_univ _ (hF h1) (hF h2), difference_ne_next (fun _ h => h) (hF h1) (hF h2)⟩
