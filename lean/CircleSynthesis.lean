import CircleShift

/-!
# Size of the Section 8 displacement

On each dyadic band the reciprocal of the affine frequency gains
1/K. The bands meeting a positive grid level start above n/512.
Their geometric tail therefore costs at most 1024/n.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SectionEight
open IntegerBands SignedGrid SectionSeven SectionNine Filter
open SectionFive (Scale)
open scoped Topology ComplexConjugate

variable (S : Scale)

lemma inverse_tail (j m : ℕ) :
    ∑ k ∈ Finset.Ico j m, 1 / dyad k ≤ 2 / dyad j := by
  have hsum : HasSum (fun k : ℕ => 1 / dyad k) 2 := by
    simpa [dyad,one_div,inv_pow] using
      (show HasSum (fun k : ℕ => ((2:ℝ)⁻¹)^k) 2 by
        convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹) (by norm_num) using 1
        norm_num)
  rw [Finset.sum_Ico_eq_sum_range]
  have he (k : ℕ) : 1 / dyad (j+k) = (1 / dyad k) / dyad j := by
    unfold dyad
    rw [pow_add,mul_comm,div_mul_eq_div_div]
  simp only [he, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    ((hsum.summable.sum_le_tsum _ (fun k _ => by have := dyad_pos k; positivity)).trans_eq
      hsum.tsum_eq) (dyad_pos j).le

lemma inverse_size {ℓ j : ℕ} (hj : 1 / dyad j^4 ≤ 512^4 * sampleMass S.n ℓ) :
    1 / dyad j ≤ 512 * (if ℓ=0 then 1 else 1/(S.n ℓ:ℝ)) := by
  have hh := dyad_pos j
  have hn := S.n_pos ℓ
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by split <;> positivity)
  split_ifs with hl
  · simpa [div_pow,sampleMass,hl] using hj
  · simpa [div_pow,mul_pow,sampleMass,hl] using hj

lemma division_split (ℓ : ℕ) (u : Seq) (y : ℝ) :
    ∃ j m : ℕ, 1 / dyad j ≤ 512 * (if ℓ=0 then 1 else 1/(S.n ℓ:ℝ)) ∧
    poly (indices S ℓ) (samples (division S ℓ) * u) y =
    ∑ k ∈ Finset.Ico j m, test partition k (samples (division S ℓ) * u) y := by
  let T := S.tree (fun _ => true)
  have hc := scheme_cutoffs S.n S.n_pos T.grid (fun _ => rfl) (fun _ => 0)
  obtain ⟨j,m,hj,hm⟩ := hc.range ℓ
  refine ⟨j, m, inverse_size S hj, ?_⟩
  let v := samples (division S ℓ) * u
  have hz (i : ℤ) (hi : i ∉ indices S ℓ) : v i = 0 := by
    unfold v
    rw [Pi.mul_apply,division_at,theta_off S ℓ i hi,Complex.ofReal_zero,zero_mul,zero_div]
  have he (k : ℕ) : test partition k v y =
      ∑ i ∈ indices S ℓ, piece partition k v i * wave i y := by
    let f (i : ℤ) := piece partition k v i * wave i y
    trans ∑' i : ℤ, f i
    · symm
      apply tsum_eq_sum (s:=index k)
      intro i hi
      have h : cutoff partition k i = 0 :=
        by_contra fun ne => hi (mem_index_of_ne partition_bands ne)
      simp [f,piece,h]
    · exact tsum_eq_sum (fun i hi => by simp [f,piece,hz i hi])
  change poly (indices S ℓ) v y = ∑ k ∈ Finset.Ico j m, test partition k v y
  simp_rw [he]
  rw [Finset.sum_comm,poly]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ht : theta S ℓ i = 0
  · have hv : v i = 0 := by
      unfold v
      rw [Pi.mul_apply,division_at,ht,Complex.ofReal_zero,zero_mul,zero_div]
    simp [hv,piece]
  have hv := partition_bands.finite_partition (hm i ht)
  simp only [piece,← Finset.sum_mul,hv,one_mul]

def deltaConstant := circleConstant bandConstant * divConstant * 1024

lemma deltaConstant_pos : 0 < deltaConstant := by
  have := bandConstant_pos
  have := divConstant_pos
  unfold deltaConstant circleConstant
  positivity

theorem displacement_small {u : Seq} (hu : u ∈ admissible partition (1/(S.N:ℝ)^20)) :
    Small S deltaConstant (displacement S u) := by
  intro ℓ r
  let R := 1/(S.N:ℝ)^20
  let y := -(r.val/(S.n ℓ:ℝ))
  obtain ⟨j,m,hj,hm⟩ := division_split S ℓ u y
  rw [synthesis, norm_mul,phase,Complex.norm_exp_ofReal_mul_I,one_mul,hm]
  have hC : 0 ≤ circleConstant bandConstant := by
    unfold circleConstant
    have := bandConstant_pos
    positivity
  have hd := divConstant_pos
  have hr : 0 ≤ R := by unfold R; positivity
  apply (norm_sum_le _ _).trans
  apply le_trans (b:= circleConstant bandConstant * divConstant * R *
    (∑ k ∈ Finset.Ico j m, 1 / dyad k))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    apply (multiply_band partition_bands (divCut_symbol S k ℓ) hr hu.2 y).trans
    exact le_of_eq (by ring)
  · have h0 : 2/dyad j ≤ 1024 * (if ℓ=0 then 1 else 1/(S.n ℓ:ℝ)) := by
      rw [div_eq_mul_one_div (2:ℝ)]
      linarith
    apply (mul_le_mul_of_nonneg_left ((inverse_tail j m).trans h0) (by positivity)).trans
    exact le_of_eq (by unfold deltaConstant R; ring)

#print axioms displacement_small
end SectionEight
