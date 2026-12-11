/- Mathlib2 分片 68（forge 自动维护，追加式）。 -/
import Mathlib
import Mathlib2.Shard.S0067
set_option maxHeartbeats 400000
namespace Mathlib2

-- forge:entry x1605_01506_biorthogonal_bound kind=proved origin=conjecture
section
/- Core linear-algebraic argument in the proof of Lemma 1 (lines 176–180). -/
theorem x1605_01506_biorthogonal_bound (F : Type) [Field F] (m : ℕ) (A : Type) [Fintype A] (u v : A → Fin m → F) (horth : ∀ a b : A, (∑ i : Fin m, u a i * v b i) = 0 ↔ a ≠ b) : Fintype.card A ≤ m := by
  have hli : LinearIndependent F u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hdot : ∑ i : Fin m, (∑ a : A, c a • u a) i * v b i = 0 := by
      rw [hc]; simp
    have hswap : ∑ i : Fin m, (∑ a : A, c a • u a) i * v b i =
        ∑ a : A, c a * (∑ i : Fin m, u a i * v b i) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    rw [hswap] at hdot
    rw [Finset.sum_eq_single b] at hdot
    · have hne : (∑ i : Fin m, u b i * v b i) ≠ 0 := by
        intro h0; exact (horth b b).mp h0 rfl
      exact (mul_eq_zero.mp hdot).resolve_right hne
    · intro a _ hab
      rw [(horth a b).mpr hab, mul_zero]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hle := hli.fintype_card_le_finrank
  simpa [Module.finrank_pi_fintype] using hle
end

-- forge:entry x1907_00847_even_indep kind=proved origin=conjecture
section
/- Baseline remark in Sec. 1 showing 2^{n-1} vertices can induce an empty subgraph of Q^n. -/
theorem x1907_00847_even_indep (n : ℕ) (hn : 1 ≤ n) : ∃ S : Finset (Fin n → Bool), S.card = 2 ^ (n - 1) ∧ (x1907_00847_cubeGraph n).IsIndepSet (S : Set (Fin n → Bool)) := by
  let parity : (Fin n → Bool) → Bool := fun x => (Finset.univ.filter (fun i : Fin n => x i = true)).card % 2 == 0
  let S : Finset (Fin n → Bool) := Finset.univ.filter (fun x => parity x = true)
  refine ⟨S, ?_, ?_⟩
  · let i0 : Fin n := ⟨0, by omega⟩
    let flip0 : (Fin n → Bool) → (Fin n → Bool) := fun x i => if i = i0 then !x i else x i
    have hflip_inv : ∀ x, flip0 (flip0 x) = x := by
      intro x; ext i; dsimp [flip0]; split_ifs <;> simp
    have hflip_par : ∀ x, parity (flip0 x) = !parity x := by
      intro x
      have hcard : ∀ y : Fin n → Bool,
          (Finset.univ.filter (fun i : Fin n => y i = true)).card =
          (if y i0 = true then 1 else 0) + ((Finset.univ.erase i0).filter (fun i : Fin n => y i = true)).card := by
        intro y
        have hu : Finset.univ = insert i0 (Finset.univ.erase i0) := (Finset.insert_erase (Finset.mem_univ i0)).symm
        conv_lhs => rw [hu, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp)]; omega
        · omega
      have herase : (Finset.univ.erase i0).filter (fun i : Fin n => flip0 x i = true) =
          (Finset.univ.erase i0).filter (fun i : Fin n => x i = true) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, flip0]
        constructor <;> rintro ⟨hne, h⟩ <;> refine ⟨hne, ?_⟩ <;> simp [hne] at h ⊢ <;> exact h
      have h1 := hcard (flip0 x)
      have h2 := hcard x
      rw [herase] at h1
      dsimp [parity]
      have h0 : flip0 x i0 = !x i0 := by simp [flip0]
      rw [h0] at h1
      set r := ((Finset.univ.erase i0).filter (fun i : Fin n => x i = true)).card
      have hr : r % 2 = 0 ∨ r % 2 = 1 := Nat.mod_two_eq_zero_or_one r
      cases hx0 : x i0 <;> simp only [hx0, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h1 h2 <;>
        rw [h1, h2] <;> (rcases hr with hr | hr <;> simp [Nat.add_mod, hr])
    have hcompl : (Finset.univ.filter (fun x : Fin n → Bool => parity x = false)).card = S.card := by
      refine Finset.card_bij (fun x _ => flip0 x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hflip_par, hx, Bool.not_false]
      · intro a _ b _ h; rw [← hflip_inv a, ← hflip_inv b, h]
      · intro y hy
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨flip0 y, ?_, hflip_inv y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hflip_par, hy, Bool.not_true]
    have hsum : S.card + (Finset.univ.filter (fun x : Fin n → Bool => parity x = false)).card = 2 ^ n := by
      have hneg : Finset.univ.filter (fun x : Fin n → Bool => parity x = false) =
          Finset.univ.filter (fun x : Fin n → Bool => ¬ (parity x = true)) := by
        ext x; simp
      rw [hneg, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hcompl] at hsum
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  · intro u hu v hv _ hadj
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hadj
    have hdiff : ∀ i : Fin n, i ≠ k → u i = v i := by
      intro i hik
      by_contra hne
      have hi : i ∈ Finset.univ.filter (fun j : Fin n => u j ≠ v j) := by simp [hne]
      rw [hk, Finset.mem_singleton] at hi
      exact hik hi
    have hk_ne : u k ≠ v k := by
      have : k ∈ Finset.univ.filter (fun j : Fin n => u j ≠ v j) := by rw [hk]; simp
      simpa using this
    have hcard : ∀ y : Fin n → Bool,
        (Finset.univ.filter (fun i : Fin n => y i = true)).card =
        (if y k = true then 1 else 0) + ((Finset.univ.erase k).filter (fun i : Fin n => y i = true)).card := by
      intro y
      have huni : Finset.univ = insert k (Finset.univ.erase k) := (Finset.insert_erase (Finset.mem_univ k)).symm
      conv_lhs => rw [huni, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]; omega
      · omega
    have herase : (Finset.univ.erase k).filter (fun i : Fin n => u i = true) =
        (Finset.univ.erase k).filter (fun i : Fin n => v i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor <;> rintro ⟨hne, h⟩ <;> exact ⟨hne, by rw [← hdiff i hne] at *; exact h⟩
    have h1 := hcard u
    have h2 := hcard v
    rw [herase] at h1
    dsimp [parity] at hu hv
    cases huk : u k <;> cases hvk : v k
    · exact hk_ne (by rw [huk, hvk])
    · simp only [huk, hvk, ↓reduceIte, Bool.false_eq_true, zero_add] at h1 h2
      rw [h1] at hu; rw [h2] at hv; simp only [beq_iff_eq] at hu hv; omega
    · simp only [huk, hvk, ↓reduceIte, Bool.false_eq_true, zero_add] at h1 h2
      rw [h1] at hu; rw [h2] at hv; simp only [beq_iff_eq] at hu hv; omega
    · exact hk_ne (by rw [huk, hvk])
end

-- forge:entry x1907_00847_lem2_2 kind=proved origin=conjecture
section
/- Core algebraic identities of Lemma 2.2 implying eigenvalues are ±√n with equal multiplicity. -/
theorem x1907_00847_lem2_2 (n : ℕ) : x1907_00847_huangMatrix n * x1907_00847_huangMatrix n = (n : ℝ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) ∧ Matrix.trace (x1907_00847_huangMatrix n) = 0 := by
  induction n with
  | zero =>
    constructor
    · ext x y; simp [x1907_00847_huangMatrix]
    · simp [x1907_00847_huangMatrix, Matrix.trace]
  | succ n ih =>
    obtain ⟨ih_sq, ih_tr⟩ := ih
    have hsplit : ∀ (f : (Fin (n + 1) → Bool) → ℝ),
        ∑ z : Fin (n + 1) → Bool, f z =
        (∑ z' : Fin n → Bool, f (Fin.cons false z')) + (∑ z' : Fin n → Bool, f (Fin.cons true z')) := by
      intro f
      let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun z => (z 0, Fin.tail z)
          left_inv := fun ⟨b, z'⟩ => by simp [Fin.cons_zero, Fin.tail_cons]
          right_inv := fun z => by ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp [e, add_comm]
    constructor
    · ext x y
      rw [Matrix.mul_apply, hsplit]
      have hsq_xy : ∑ z' : Fin n → Bool, x1907_00847_huangMatrix n (Fin.tail x) z' * x1907_00847_huangMatrix n z' (Fin.tail y) =
          if Fin.tail x = Fin.tail y then (n : ℝ) else 0 := by
        have h := congrFun (congrFun ih_sq (Fin.tail x)) (Fin.tail y)
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      cases hx : x 0 <;> cases hy : y 0
      · simp only [x1907_00847_huangMatrix, hx, hy, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false]
        have h1 : ∑ z' : Fin n → Bool, (if Fin.tail x = z' then (1 : ℝ) else 0) * (if z' = Fin.tail y then 1 else 0) =
            if Fin.tail x = Fin.tail y then 1 else 0 := by
          rw [Finset.sum_eq_single (Fin.tail x)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        rw [hsq_xy, h1]
        have heq_xy : x = y ↔ Fin.tail x = Fin.tail y := by
          constructor
          · intro h; rw [h]
          · intro h; ext i; refine Fin.cases ?_ ?_ i
            · rw [hx, hy]
            · intro j; exact congrFun h j
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, heq_xy]
        split_ifs <;> push_cast <;> ring
      · simp only [x1907_00847_huangMatrix, hx, hy, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false]
        have h1 : ∑ z' : Fin n → Bool, x1907_00847_huangMatrix n (Fin.tail x) z' * (if z' = Fin.tail y then (1 : ℝ) else 0) =
            x1907_00847_huangMatrix n (Fin.tail x) (Fin.tail y) := by
          rw [Finset.sum_eq_single (Fin.tail y)]
          · simp
          · intro b _ hb; simp [hb]
          · simp
        have h2 : ∑ z' : Fin n → Bool, (if Fin.tail x = z' then (1 : ℝ) else 0) * (-x1907_00847_huangMatrix n z' (Fin.tail y)) =
            -x1907_00847_huangMatrix n (Fin.tail x) (Fin.tail y) := by
          rw [Finset.sum_eq_single (Fin.tail x)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        have hne : x ≠ y := fun h => by rw [h, hy] at hx; cases hx
        simp only [Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte, smul_zero]
        rw [h1, h2]; ring
      · simp only [x1907_00847_huangMatrix, hx, hy, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false]
        have h1 : ∑ z' : Fin n → Bool, (if Fin.tail x = z' then (1 : ℝ) else 0) * x1907_00847_huangMatrix n z' (Fin.tail y) =
            x1907_00847_huangMatrix n (Fin.tail x) (Fin.tail y) := by
          rw [Finset.sum_eq_single (Fin.tail x)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        have h2 : ∑ z' : Fin n → Bool, (-x1907_00847_huangMatrix n (Fin.tail x) z') * (if z' = Fin.tail y then (1 : ℝ) else 0) =
            -x1907_00847_huangMatrix n (Fin.tail x) (Fin.tail y) := by
          rw [Finset.sum_eq_single (Fin.tail y)]
          · simp
          · intro b _ hb; simp [hb]
          · simp
        have hne : x ≠ y := fun h => by rw [h, hy] at hx; cases hx
        simp only [Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte, smul_zero]
        rw [h1, h2]; ring
      · simp only [x1907_00847_huangMatrix, hx, hy, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false, neg_mul_neg]
        have h1 : ∑ z' : Fin n → Bool, (if Fin.tail x = z' then (1 : ℝ) else 0) * (if z' = Fin.tail y then 1 else 0) =
            if Fin.tail x = Fin.tail y then 1 else 0 := by
          rw [Finset.sum_eq_single (Fin.tail x)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        rw [h1, hsq_xy]
        have heq_xy : x = y ↔ Fin.tail x = Fin.tail y := by
          constructor
          · intro h; rw [h]
          · intro h; ext i; refine Fin.cases ?_ ?_ i
            · rw [hx, hy]
            · intro j; exact congrFun h j
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, heq_xy]
        split_ifs <;> push_cast <;> ring
    · simp only [Matrix.trace, Matrix.diag]
      rw [hsplit]
      simp only [x1907_00847_huangMatrix, Fin.cons_zero, Fin.tail_cons, ↓reduceIte, Bool.true_eq_false,
        Finset.sum_neg_distrib]
      ring
end

-- forge:entry x1605_09223_monomial_compl kind=proved origin=conjecture
section
/- Key duality step in the proof of Theorem 4 (line 117). -/
theorem x1605_09223_monomial_compl (q n d : ℕ) (hq : 1 ≤ q) (hd : d ≤ (q - 1) * n) : q ^ n ≤ x1605_09223_monomialCount q n d + x1605_09223_monomialCount q n ((q - 1) * n - d) := by
  unfold x1605_09223_monomialCount
  have htot : q ^ n = (Finset.univ.filter (fun e : Fin n → Fin q => ∑ i : Fin n, (e i : ℕ) ≤ d)).card +
      (Finset.univ.filter (fun e : Fin n → Fin q => ¬ (∑ i : Fin n, (e i : ℕ) ≤ d))).card := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [htot]
  apply Nat.add_le_add_left
  refine Finset.card_le_card_of_injOn (fun (e : Fin n → Fin q) (i : Fin n) => (⟨q - 1 - (e i : ℕ), by have := (e i).isLt; omega⟩ : Fin q)) ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at he ⊢
    have hsum : ∑ i : Fin n, (q - 1 - (e i : ℕ)) + ∑ i : Fin n, (e i : ℕ) = (q - 1) * n := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ i : Fin n, (q - 1 - (e i : ℕ)) + (e i : ℕ) = q - 1 := fun i => by have := (e i).isLt; omega
      simp_rw [hpt]
      simp [mul_comm]
    omega
  · intro e1 _ e2 _ heq
    ext i
    have hi := congrArg Fin.val (congrFun heq i)
    dsimp at hi
    have h1 := (e1 i).isLt
    have h2 := (e2 i).isLt
    omega
end

-- forge:entry x1605_09223_max_support kind=proved origin=conjecture
section
/- Linear-algebraic support lemma used in the proof of Theorem 4 (line 107). -/
theorem x1605_09223_max_support (F : Type) [Field F] (X : Type) [Fintype X] [DecidableEq X] (V : Submodule F (X → F)) : ∃ f ∈ V, open Classical in Module.finrank F V ≤ (Finset.univ.filter (fun x : X => f x ≠ 0)).card := by
  classical
  have hbdd : ∃ m : ℕ, (∃ f ∈ V, (Finset.univ.filter (fun x : X => f x ≠ 0)).card = m) ∧
      ∀ g ∈ V, (Finset.univ.filter (fun x : X => g x ≠ 0)).card ≤ m := by
    let S : Finset ℕ := (Finset.range (Fintype.card X + 1)).filter (fun k => ∃ f ∈ V, (Finset.univ.filter (fun x : X => f x ≠ 0)).card = k)
    have hS0 : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.zero_lt_succ _, 0, V.zero_mem, by simp⟩
    obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S id ⟨0, hS0⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at hmS
    refine ⟨m, hmS.2, fun g hg => ?_⟩
    have hg_le : (Finset.univ.filter (fun x : X => g x ≠ 0)).card < Fintype.card X + 1 :=
      Nat.lt_succ_of_le (Finset.card_le_univ _)
    exact hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg_le, g, hg, rfl⟩)
  obtain ⟨m, ⟨f, hfV, hfcard⟩, hmax⟩ := hbdd
  refine ⟨f, hfV, ?_⟩
  rw [hfcard]
  by_contra hlt
  push_neg at hlt
  let supp : Finset X := Finset.univ.filter (fun x : X => f x ≠ 0)
  let res : V →ₗ[F] (supp → F) :=
    { toFun := fun g x => g.val x.val
      map_add' := fun g1 g2 => rfl
      map_smul' := fun c g => rfl }
  have hdim : Module.finrank F (supp → F) < Module.finrank F V := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      Module.finrank_self, mul_one, hfcard]
    exact hlt
  have hnotinj : ¬ Function.Injective res := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push_neg at hnotinj
  obtain ⟨g, hgres, hgne⟩ := hnotinj
  have hgval_ne : g.val ≠ 0 := fun h => hgne (Subtype.ext h)
  have hex : ∃ x0 : X, g.val x0 ≠ 0 := by
    by_contra hall; push_neg at hall; exact hgval_ne (funext hall)
  obtain ⟨x0, hx0⟩ := hex
  have hx0_not : x0 ∉ supp := by
    intro hx0S
    have := congrFun hgres ⟨x0, hx0S⟩
    exact hx0 this
  have hsub : insert x0 supp ⊆ Finset.univ.filter (fun x : X => (f + g.val) x ≠ 0) := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
    rcases hx with rfl | hxS
    · have hfx : f x = 0 := by
        by_contra h; exact hx0_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hfx, zero_add]; exact hx0
    · have hgx : g.val x = 0 := congrFun hgres ⟨x, hxS⟩
      rw [hgx, add_zero]
      exact (Finset.mem_filter.mp hxS).2
  have hle_max := hmax (f + g.val) (V.add_mem hfV g.2)
  have hgt : m < (Finset.univ.filter (fun x : X => (f + g.val) x ≠ 0)).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx0_not, hfcard] at h1
    omega
  omega
end

end Mathlib2
