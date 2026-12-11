/- Mathlib2 分片 68（forge 自动维护，追加式）。 -/
import Mathlib
import Mathlib2.Shard.S0067
set_option maxHeartbeats 400000
namespace Mathlib2

-- forge:entry x2303_09521_erdos_szekeres kind=proved origin=conjecture
section
/- Classical Erdős-Szekeres baseline upper bound discussed in Sec. 1. -/
theorem x2303_09521_erdos_szekeres_aux_mono (r s m n : ℕ) (hmn : m ≤ n)
    (h : x2303_09521_ramseyLe r s m) : x2303_09521_ramseyLe r s n := by
  intro G
  let emb : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  let G' : SimpleGraph (Fin m) := SimpleGraph.comap emb G
  rcases h G' with ⟨C, hC, hCcard⟩ | ⟨I, hI, hIcard⟩
  · left
    refine ⟨C.map emb, ?_, by rw [Finset.card_map, hCcard]⟩
    intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_map] at hu hv
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    exact hC ha hb (fun h => huv (congrArg emb h))
  · right
    refine ⟨I.map emb, ?_, by rw [Finset.card_map, hIcard]⟩
    intro u hu v hv huv hadj
    simp only [Finset.mem_coe, Finset.mem_map] at hu hv
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    exact hI ha hb (fun h => huv (congrArg emb h)) hadj

theorem x2303_09521_erdos_szekeres (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) : x2303_09521_ramseyLe r s ((r + s - 2).choose (r - 1)) := by
  classical
  have hmain : ∀ t r s : ℕ, r + s = t → 1 ≤ r → 1 ≤ s → x2303_09521_ramseyLe r s ((r + s - 2).choose (r - 1)) := by
    intro t
    induction t with
    | zero => intro r s h hr; omega
    | succ t ih =>
      intro r s hsum hr hs
      rcases Nat.eq_or_lt_of_le hr with rfl | hr2
      · intro G
        left
        have hn : 0 < (1 + s - 2).choose (1 - 1) := by simp
        exact ⟨{⟨0, hn⟩}, by simp, by simp⟩
      · rcases Nat.eq_or_lt_of_le hs with rfl | hs2
        · intro G
          right
          have hn : 0 < (r + 1 - 2).choose (r - 1) := by
            have : r + 1 - 2 = r - 1 := by omega
            rw [this, Nat.choose_self]; omega
          exact ⟨{⟨0, hn⟩}, by simp, by simp⟩
        · set n := (r + s - 2).choose (r - 1)
          intro G
          set n1 := ((r - 1) + s - 2).choose (r - 2)
          set n2 := (r + (s - 1) - 2).choose (r - 1)
          have hpascal : n = n1 + n2 := by
            have h1 : r + s - 2 = (r + s - 3) + 1 := by omega
            have h2 : r - 1 = (r - 2) + 1 := by omega
            have h3 : (r - 1) + s - 2 = r + s - 3 := by omega
            have h4 : r + (s - 1) - 2 = r + s - 3 := by omega
            change (r + s - 2).choose (r - 1) = ((r - 1) + s - 2).choose (r - 2) + (r + (s - 1) - 2).choose (r - 1)
            rw [h3, h4, h1, h2, Nat.choose_succ_succ]
          have hn_pos : 0 < n := by
            have : r - 1 ≤ r + s - 2 := by omega
            exact Nat.choose_pos this
          let v0 : Fin n := ⟨0, hn_pos⟩
          let rest : Finset (Fin n) := Finset.univ.erase v0
          let N1 : Finset (Fin n) := rest.filter (fun v => G.Adj v0 v)
          let N2 : Finset (Fin n) := rest.filter (fun v => ¬ G.Adj v0 v)
          have hcard_sum : N1.card + N2.card = n - 1 := by
            rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem (Finset.mem_univ v0),
              Finset.card_univ, Fintype.card_fin]
          have hpig : n1 ≤ N1.card ∨ n2 ≤ N2.card := by omega
          rcases hpig with hN1 | hN2
          · have ih1 := x2303_09521_erdos_szekeres_aux_mono (r - 1) s n1 N1.card hN1
              (ih (r - 1) s (by omega) (by omega) hs)
            let e1 : Fin N1.card ≃ N1 := (Fintype.equivFinOfCardEq (Fintype.card_coe N1)).symm
            let G1 : SimpleGraph (Fin N1.card) := SimpleGraph.comap (fun i => (e1 i).val) G
            rcases ih1 G1 with ⟨C, hC, hCcard⟩ | ⟨I, hI, hIcard⟩
            · left
              let C' : Finset (Fin n) := insert v0 (C.map ⟨fun i => (e1 i).val, fun a b h => e1.injective (Subtype.ext h)⟩)
              have hv0not : v0 ∉ C.map ⟨fun i => (e1 i).val, fun a b h => e1.injective (Subtype.ext h)⟩ := by
                simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
                intro i _ hi
                change (e1 i).val = v0 at hi
                have hmem := (e1 i).2
                rw [hi] at hmem
                exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).1 rfl
              refine ⟨C', ?_, ?_⟩
              · intro u hu v hv huv
                simp only [C', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map,
                  Function.Embedding.coeFn_mk] at hu hv
                rcases hu with rfl | ⟨a, ha, rfl⟩
                · rcases hv with rfl | ⟨b, hb, rfl⟩
                  · exact absurd rfl huv
                  · exact (Finset.mem_filter.mp (e1 b).2).2
                · rcases hv with rfl | ⟨b, hb, rfl⟩
                  · exact ((Finset.mem_filter.mp (e1 a).2).2).symm
                  · exact hC ha hb (fun h => huv (by rw [h]))
              · rw [Finset.card_insert_of_notMem hv0not, Finset.card_map, hCcard]; omega
            · right
              refine ⟨I.map ⟨fun i => (e1 i).val, fun a b h => e1.injective (Subtype.ext h)⟩, ?_, by rw [Finset.card_map, hIcard]⟩
              intro u hu v hv huv hadj
              simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hu hv
              obtain ⟨a, ha, rfl⟩ := hu
              obtain ⟨b, hb, rfl⟩ := hv
              exact hI ha hb (fun h => huv (by rw [h])) hadj
          · have ih2 := x2303_09521_erdos_szekeres_aux_mono r (s - 1) n2 N2.card hN2
              (ih r (s - 1) (by omega) hr (by omega))
            let e2 : Fin N2.card ≃ N2 := (Fintype.equivFinOfCardEq (Fintype.card_coe N2)).symm
            let G2 : SimpleGraph (Fin N2.card) := SimpleGraph.comap (fun i => (e2 i).val) G
            rcases ih2 G2 with ⟨C, hC, hCcard⟩ | ⟨I, hI, hIcard⟩
            · left
              refine ⟨C.map ⟨fun i => (e2 i).val, fun a b h => e2.injective (Subtype.ext h)⟩, ?_, by rw [Finset.card_map, hCcard]⟩
              intro u hu v hv huv
              simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hu hv
              obtain ⟨a, ha, rfl⟩ := hu
              obtain ⟨b, hb, rfl⟩ := hv
              exact hC ha hb (fun h => huv (by rw [h]))
            · right
              let I' : Finset (Fin n) := insert v0 (I.map ⟨fun i => (e2 i).val, fun a b h => e2.injective (Subtype.ext h)⟩)
              have hv0not : v0 ∉ I.map ⟨fun i => (e2 i).val, fun a b h => e2.injective (Subtype.ext h)⟩ := by
                simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
                intro i _ hi
                change (e2 i).val = v0 at hi
                have hmem := (e2 i).2
                rw [hi] at hmem
                exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).1 rfl
              refine ⟨I', ?_, ?_⟩
              · intro u hu v hv huv hadj
                simp only [I', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map,
                  Function.Embedding.coeFn_mk] at hu hv
                rcases hu with rfl | ⟨a, ha, rfl⟩
                · rcases hv with rfl | ⟨b, hb, rfl⟩
                  · exact absurd rfl huv
                  · exact (Finset.mem_filter.mp (e2 b).2).2 hadj
                · rcases hv with rfl | ⟨b, hb, rfl⟩
                  · exact (Finset.mem_filter.mp (e2 a).2).2 hadj.symm
                  · exact hI ha hb (fun h => huv (by rw [h])) hadj
              · rw [Finset.card_insert_of_notMem hv0not, Finset.card_map, hIcard]; omega
  exact hmain (r + s) r s rfl hr hs
end

-- forge:entry x2007_03528_partial_sum kind=proved origin=conjecture
section
/- Discrete Abel summation identity used to deduce Corollary 1.2 from Theorem 1.1 (line 74). -/
theorem x2007_03528_partial_sum (A : Finset ℕ) (N : ℕ) (hN : 1 ≤ N) (hA : A ⊆ Finset.Icc 1 N) : (∑ n ∈ A, (1 : ℝ) / (n : ℝ)) = ((A.card : ℝ) / (N : ℝ)) + ∑ k ∈ Finset.Icc 1 (N - 1), ((A.filter (fun n => n ≤ k)).card : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) := by
  induction N generalizing A with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hsub : A ⊆ {1} := by simpa using hA
      rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp
    · let A' : Finset ℕ := A.filter (fun n => n ≤ N)
      have hA'sub : A' ⊆ Finset.Icc 1 N := by
        intro x hx
        simp only [A', Finset.mem_filter] at hx
        have := Finset.mem_Icc.mp (hA hx.1)
        exact Finset.mem_Icc.mpr ⟨this.1, hx.2⟩
      have hih := ih A' hNpos hA'sub
      have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hfilt : ∀ k ∈ Finset.Icc 1 (N - 1), A'.filter (fun n => n ≤ k) = A.filter (fun n => n ≤ k) := by
        intro k hk
        ext x
        simp only [A', Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        constructor
        · rintro ⟨⟨hxA, _⟩, hxk⟩; exact ⟨hxA, hxk⟩
        · rintro ⟨hxA, hxk⟩; exact ⟨⟨hxA, by omega⟩, hxk⟩
      have hsum_eq : ∑ k ∈ Finset.Icc 1 (N - 1), ((A'.filter (fun n => n ≤ k)).card : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) =
          ∑ k ∈ Finset.Icc 1 (N - 1), ((A.filter (fun n => n ≤ k)).card : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) :=
        Finset.sum_congr rfl fun k hk => by rw [hfilt k hk]
      rw [hsum_eq] at hih
      have hIcc_rhs : ∑ k ∈ Finset.Icc 1 (N + 1 - 1), ((A.filter (fun n => n ≤ k)).card : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) =
          ((A'.card : ℝ) * ((1 : ℝ) / (N : ℝ) - (1 : ℝ) / ((N : ℝ) + 1))) +
          ∑ k ∈ Finset.Icc 1 (N - 1), ((A.filter (fun n => n ≤ k)).card : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) := by
        have h1 : N + 1 - 1 = N := by omega
        rw [h1, hIcc, Finset.sum_insert (by simp; omega)]
      rw [hIcc_rhs]
      by_cases hmem : N + 1 ∈ A
      · have hAeq : A = insert (N + 1) A' := by
          ext x
          simp only [A', Finset.mem_insert, Finset.mem_filter]
          constructor
          · intro hxA
            have hx := Finset.mem_Icc.mp (hA hxA)
            by_cases hxe : x = N + 1
            · exact Or.inl hxe
            · exact Or.inr ⟨hxA, by omega⟩
          · rintro (rfl | ⟨hxA, _⟩)
            · exact hmem
            · exact hxA
        have hnotmem : N + 1 ∉ A' := by simp [A']
        have hsumA : ∑ n ∈ A, (1 : ℝ) / (n : ℝ) = (1 : ℝ) / ((N + 1 : ℕ) : ℝ) + ∑ n ∈ A', (1 : ℝ) / (n : ℝ) := by
          rw [hAeq, Finset.sum_insert hnotmem]
        have hcardA : A.card = A'.card + 1 := by
          rw [hAeq, Finset.card_insert_of_notMem hnotmem]
        rw [hsumA, hcardA, hih]
        push_cast
        ring
      · have hAeq : A = A' := by
          ext x
          simp only [A', Finset.mem_filter, iff_self_and]
          intro hxA
          have hx := Finset.mem_Icc.mp (hA hxA)
          have hne : x ≠ N + 1 := fun h => hmem (h ▸ hxA)
          omega
        have hsumA : ∑ n ∈ A, (1 : ℝ) / (n : ℝ) = ∑ n ∈ A', (1 : ℝ) / (n : ℝ) := by rw [hAeq]
        have hcardA : A.card = A'.card := by rw [hAeq]
        rw [hsumA, hcardA, hih]
        push_cast
        ring
end

-- forge:entry x1311_4788_orth_invariance kind=proved origin=conjecture
section
/- Key orthogonal invariance observation in Sec. 1 (line 56). -/
theorem x1311_4788_orth_invariance (F : Type) [CommRing F] (d : ℕ) (M : Matrix (Fin d) (Fin d) F) (hM : M.transpose * M = 1) (x y : Fin d → F) : x1311_4788_sqDist (M.mulVec x) (M.mulVec y) = x1311_4788_sqDist x y := by
  unfold x1311_4788_sqDist
  let z : Fin d → F := x - y
  have hsub : M.mulVec x - M.mulVec y = M.mulVec z := (Matrix.mulVec_sub M x y).symm
  have h1 : ∑ i : Fin d, (M.mulVec x i - M.mulVec y i) ^ 2 = dotProduct (M.mulVec z) (M.mulVec z) := by
    simp only [dotProduct, sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := congrFun hsub i
    simp only [Pi.sub_apply] at hi
    rw [hi]
  have h2 : ∑ i : Fin d, (x i - y i) ^ 2 = dotProduct z z := by
    simp only [dotProduct, sq, z, Pi.sub_apply]
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
end

-- forge:entry x1311_4788_motion_dist_card kind=proved origin=conjecture
section
/- Group action invariance of Δ(E) under F_q^d ⋊ O_d(F_q) (Def. 1.1). -/
theorem x1311_4788_motion_dist_card (F : Type) [CommRing F] [DecidableEq F] (d : ℕ) (M : Matrix (Fin d) (Fin d) F) (hM : M.transpose * M = 1) (z : Fin d → F) (E : Finset (Fin d → F)) : (((E.image (fun x => z + M.mulVec x)).product (E.image (fun x => z + M.mulVec x))).image (fun p => x1311_4788_sqDist p.1 p.2)) = ((E.product E).image (fun p => x1311_4788_sqDist p.1 p.2)) := by
  have htrans : ∀ x y : Fin d → F, x1311_4788_sqDist (z + M.mulVec x) (z + M.mulVec y) = x1311_4788_sqDist x y := by
    intro x y
    rw [← x1311_4788_orth_invariance F d M hM x y]
    unfold x1311_4788_sqDist
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring
  ext r
  simp only [Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
    exact ⟨x, y, ⟨hx, hy⟩, (htrans x y).symm⟩
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨z + M.mulVec x, z + M.mulVec y, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, htrans x y⟩
end

end Mathlib2
