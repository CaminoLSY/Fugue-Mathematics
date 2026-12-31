  
                                              

                                                                               
                                   

                                    

                                        
                                                              
                                                                                   
                                                                       
                                         

                                                        
                                                                               
                                                                 
                                                                  
                                                                      
                                                            
                                                                                 
                                                                 

                                
                                                             

                                                           
                                                   
                                                             
                                                                          
                                                                 
                                         
                                      
                                                                  
                                                       
                    
                                                                     
                                        
                                                                  
                                      
                                                                  
                                                           

                                                      
                                                       
                                                               

                                           
                                     
                                                   

                                                     
                                                 
  

import Fugue.Theorem.AffineFixedPoint

namespace Fugue

/-! ## T2：主闭上链判据（we record） -/

                                                            
                                                                

                                            
                                          
                                                   
                                          
                         
def IsPrincipalCocycle {M K : Type*} [Monoid M] [Ring K] {D : ℕ}
    (R : AffineCyclicRep M K D) : Prop :=
  ∃ u : Fin D → K, ∀ g, R.offset g = Matrix.mulVec (R.linear g) u - u

/-- 良定性注记（we record）：`IsPrincipalCocycle` 只作用于已满足余闭环的
`offset`——该性质由结构场 `AffineCyclicRep.map_offset` 自身承载
（复用字段，无需额外假设）。 -/
theorem offset_isCocycle {M K : Type*} [Monoid M] [Semiring K] {D : ℕ}
    (R : AffineCyclicRep M K D) (g h : M) :
    R.offset (g * h) = Matrix.mulVec (R.linear g) (R.offset h) + R.offset g :=
  R.map_offset g h

/-- 主陪集函数必为闭上链（we record，两行计算）：对任意满足乘法性的线性部分
`A` 与任意 `u`，`b g := A g *ᵥ u - u` 满足 `map_offset` 型余闭环
`b (g*h) = A g *ᵥ (b h) + b g`。这保证 `IsPrincipalCocycle` 的见证形状与
仿射表示的余闭环相容。 -/
theorem coboundary_isCocycle {M K : Type*} [Monoid M] [Ring K] {D : ℕ}
    (A : M → Matrix (Fin D) (Fin D) K) (hA : ∀ g h, A (g * h) = A g * A h)
    (u : Fin D → K) (g h : M) :
    Matrix.mulVec (A (g * h)) u - u
      = Matrix.mulVec (A g) (Matrix.mulVec (A h) u - u)
        + (Matrix.mulVec (A g) u - u) := by
  rw [hA, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  abel

/-! ## T1 的 Nonempty 包装（we record；引用既有 `toAffineCyclicRep`） -/

/-- T1（we record，definition lemma 的 Nonempty 包装）：线性可行于 `D` 维
蕴含仿射可行于 `D` 维。核心构造是既有的
`LinearCyclicRep.toAffineCyclicRep`（`AffineToLinear.lean:25`，零平移忘却）。 -/
theorem nonempty_affine_of_nonempty_linear {M K : Type*} [Monoid M] [Semiring K]
    {D : ℕ} (h : Nonempty (LinearCyclicRep M K D)) :
    Nonempty (AffineCyclicRep M K D) :=
  h.map LinearCyclicRep.toAffineCyclicRep

/-! ## T5 / P2a：逐表示证书桥（we record；一般幺半群） -/

                                                   
                                              
                                                         
                                                                      
                                 
                                                     
theorem nonempty_linear_of_isPrincipalCocycle {M K : Type*} [Monoid M] [Ring K]
    {D : ℕ} (R : AffineCyclicRep M K D) (h : IsPrincipalCocycle R) :
    Nonempty (LinearCyclicRep M K D) := by
  obtain ⟨u, hR⟩ := h
  have hu : ∀ k : M, Matrix.mulVec (R.linear k) u = R.offset k + u := fun k => by
    rw [hR k]; abel
  refine ⟨{
    rep :=
      {
        toFun := R.linear
        map_mul := R.map_linear
        map_one := R.map_one_linear
        injective := by
          intro g h e
          refine R.injective (Prod.ext e ?_)
          have h1 : Matrix.mulVec (R.linear g) (-u) + R.offset g = -u := by
            rw [hR g, Matrix.mulVec_neg]; abel
          have h2 : Matrix.mulVec (R.linear h) (-u) + R.offset h = -u := by
            rw [hR h, Matrix.mulVec_neg]; abel
          rw [← e] at h2
          exact add_left_cancel (h1.trans h2.symm) }
    v₀ := R.v₀ + u
    cyclic := by
      intro g h e
      dsimp only at e
      refine R.cyclic ?_
      rw [Matrix.mulVec_add, Matrix.mulVec_add] at e
      rw [hu g, hu h, ← add_assoc, ← add_assoc] at e
      exact add_right_cancel e }⟩

/-! ## T4：存在量词桥（登记引理；重言性已声明） -/

                                         
                                      
                                  
theorem exists_principal_cocycle_iff_nonempty_linear {M K : Type*} [Monoid M] [Ring K]
    {D : ℕ} :
    (∃ R : AffineCyclicRep M K D, IsPrincipalCocycle R) ↔
      Nonempty (LinearCyclicRep M K D) := by
  constructor
  · rintro ⟨R, hR⟩
    exact nonempty_linear_of_isPrincipalCocycle R hR
  · rintro ⟨L⟩
    refine ⟨L.toAffineCyclicRep, ⟨0, ?_⟩⟩
    intro g
    simp [LinearCyclicRep.toAffineCyclicRep, Matrix.mulVec_zero]

/-! ## P3 → T2 桥（we record） -/

/-- P3 → T2 桥（we record）：既有平均不动点定理
（`AffineFixedPoint.lean:33`，有限群 + 阶在 `K` 中可逆）给出的不动点 `w`
即主闭上链见证：`u := -w` 满足 `offset g = A_g *ᵥ u - u`。
两行计算，同时校验本文件主闭上链符号约定与仓内不动点约定的一致性。 -/
theorem isPrincipalCocycle_of_card_ne_zero
    {G K : Type*} [Group G] [Fintype G] [Field K] {D : ℕ}
    (R : AffineCyclicRep G K D) (hcard : (Fintype.card G : K) ≠ 0) :
    IsPrincipalCocycle R := by
  obtain ⟨w, hw⟩ := affine_fixed_point_of_card_ne_zero R hcard
  refine ⟨-w, fun g => ?_⟩
  have hsub : R.offset g = w - Matrix.mulVec (R.linear g) w :=
    eq_sub_of_add_eq' (hw g)
  rw [hsub, Matrix.mulVec_neg]
  abel

/-! ## 容量层 0/1 二分（we record；合取既有 P1 与 T1 包装） -/

/-- 容量层 0/1 二分（we record）：仿射可行于 `D` 维时，线性可行于 `D` 维
（T1 平凡包含方向）或 `D + 1` 维（既有块嵌入 P1，
`AffineToLinear.lean:225`）至少居其一；Aff–Lin 间隙被夹在 `{0, 1}`。
`[CommSemiring K]` 来自既有块嵌入定理的域要求。 -/
theorem nonempty_linear_d_or_succ_of_nonempty_affine {M K : Type*} [Monoid M]
    [CommSemiring K] {D : ℕ} (h : Nonempty (AffineCyclicRep M K D)) :
    Nonempty (LinearCyclicRep M K D) ∨ Nonempty (LinearCyclicRep M K (D + 1)) := by
  by_cases hx : Nonempty (LinearCyclicRep M K D)
  · exact Or.inl hx
  · exact Or.inr (affine_nonempty_to_linear_nonempty h)

end Fugue
