-- This is a generic paylopad implementation of what is found in 'octree.fut' 
-- hence there is some overlap.

import "lib/github.com/athas/vector/vspace"
import "lib/github.com/diku-dk/sorts/radix_sort"
import "radixtree"
import "physics"

module vec3 = mk_vspace_3d f32
type vec3 = vec3.vector
type position = vec3.vector

def vec (x, y, z) : vec3 = {x,y,z}

-- Octree is structural only: leaves hold `rep` which indexes 
-- into payload array.
type node_agg = { position: position, 
                  mass: f32, 
                  rep: i32 }

type octnode = { rep: i32,
                   children: [8]i32,
                   parent: i32,
                   tree_level: i32,
                   is_leaf: bool }

-- | takes radix tree, assumes mortons are sorted.
def mk_octree_generic [m] (inners : [m]inner) : [] octnode =
  -- (6)-(7) from karras2012. In addition, we also assign child pointers.
  let root_delta = inners[0].delta_node
  let edge delta_c delta_p : i32 = (delta_c / 3) - (delta_p / 3)
  let get_delta ptr = match ptr
                      case #leaf _i -> u64.num_bits + 2 -- u32.num_bits + 1
                      case #inner i -> #[unsafe] inners[i].delta_node
  let edges =
    map (\n ->
           let left_edge = edge (get_delta n.left) n.delta_node
           let right_edge = edge (get_delta n.right) n.delta_node
           in {left = left_edge, right = right_edge}
        ) inners
  let prefix_sum = edges |> map (\{left, right} ->
                                  (i32.bool (left > 0)) +
                                  (i32.bool (right > 0)))
                         |> scan (+) 0
  let size = i64.i32 (last prefix_sum) + 1
  let ranges = map (+ 1) (rotate (-1) prefix_sum) with [0] = 1
  let (is, vs) = map (\x -> (i64.i32 x, 1)) (tail ranges) |> unzip
  let I_rad = hist (+) 0 size is vs |> scan (+) (0 : i32)

  let octree =
    map2 (\i rp ->
           let i = i32.i64 i
           -- Always relative to root.
           let radix_parent = inners[rp]
           let edges' = edges[rp]
           let beginning = ranges[rp]

           let node_level = (radix_parent.delta_node) / 3 - root_delta / 3
           let left_edge = edges'.left
           let is_left = left_edge > 0 && beginning == i
           let tree_level =
             if i == 0 then 0 else
               node_level + (if is_left then left_edge else edges'.right)
           let child = if is_left then radix_parent.left
                       else radix_parent.right
           let is_leaf = i != 0 &&
                         match child
                           case #leaf _i -> true
                           case #inner _i -> false

           let unpack ridx : i32 =
             match ridx
               case #inner ind -> ind
               case #leaf ind -> ind

           let rep = if is_leaf then unpack child else -1

           let parent =
             if i == 0 then -1 -- root node.
             else let ridx = rp
                  let parent' = -1
                  let (parent', _) =
                    loop (parent', ridx) while parent' == -1 do -- O(3)
                      let parent_ridx = inners[ridx].parent
                      in if parent_ridx == -1 -- octree root is parent
                        then (0, parent_ridx)
                        else
                          -- we checked parent_ridx != -1, so it must
                          -- be a pointer to a node in the radix tree,
                          -- which are assumed to be valid.
                          let parent_lchild = unpack inners[parent_ridx].left
                          let parent_edges = edges[parent_ridx]

                          let is_left = parent_lchild == ridx
                          let edge_weight = if is_left then
                                              parent_edges.left
                                            else parent_edges.right
                          in if edge_weight != 0 -- find parent in 
                                                 -- range
                            then
                              let start = ranges[parent_ridx]
                              in (if is_left
                                then start
                                else start +
                                  (1 * (i32.bool (parent_edges.left > 0)))
                                , parent_ridx)
                            else (parent', parent_ridx)
                  in parent'

           let ne : i32 = -1
           let children =
             let arr = replicate 8 ne in
             if is_leaf then arr
             else
               let ridx = if i == 0 then 0 else unpack child
               let lvl : i32 = 0
               let to_check  = [2, 0, 0]
               let child_idx : i32 = 0
               let (arr', _, _, _, _) =
                 loop (arr, to_check, child_idx, ridx, lvl)
                 while to_check[0] > 0 do
                     --- lvl can be 0, 1 or 2.  Hence it is safe to
                     --- index into to_check with lvl.
                     --- child_idx should also stay between 0 and 7 when
                     --- loop condition is true.
                     if to_check[lvl] == 2 then -- check right edge
                       if edges[ridx].left != 0 then
                         let start = ranges[ridx]
                         let arr[child_idx] = start
                         let child_idx = child_idx + 1
                         let to_check[lvl] = 1
                         in (arr, to_check, child_idx, ridx, lvl)
                       else --- move down one level
                         let ridx = unpack inners[ridx].left
                         let lvl = lvl + 1
                         let to_check[lvl] = 2
                         in (arr, to_check, child_idx, ridx, lvl)
                     else if to_check[lvl] == 1 then -- check left edge 
                       if edges[ridx].right != 0 then
                         let start = ranges[ridx]
                         let arr[child_idx] =
                           start + (i32.bool (edges[ridx].left > 0)) * 1
                         let child_idx = child_idx + 1
                         let to_check[lvl] = 0
                         in (arr, to_check, child_idx, ridx, lvl)
                       else -- move down one level
                         let ridx = unpack inners[ridx].right
                         let lvl = lvl + 1
                         let to_check[lvl] = 2
                         in (arr, to_check, child_idx, ridx, lvl)
                     else
                       let ridx = inners[ridx].parent
                       let lvl = lvl - 1
                       let to_check[lvl] = to_check[lvl] - (1 : i32)
                       in (arr, to_check, child_idx, ridx, lvl)
               in arr'
             in {rep, children, parent, tree_level, is_leaf}
         ) (iota size) I_rad
           in octree

-- | Expands a 10-bit integer into 30 bits by inserting 2 zeros after
-- each bit.
def expand_bits (v: u32) : u32 =
  let v = (v * 0x00010001) & 0xFF0000FF
  let v = (v * 0x00000101) & 0x0F00F00F
  let v = (v * 0x00000011) & 0xC30C30C3
  let v = (v * 0x00000005) & 0x49249249
  in v

def morton_3D {x,y,z} : u32 =
  let x = f32.min (f32.max(x * 1024) 0) 1023
  let y = f32.min (f32.max(y * 1024) 0) 1023
  let z = f32.min (f32.max(z * 1024) 0) 1023
  let xx = expand_bits (u32.f32 x)
  let yy = expand_bits (u32.f32 y)
  let zz = expand_bits (u32.f32 z)
  in xx * 4 + yy * 2 + zz

-- Modified from the original in `octree.fut`. 
-- This builds a parallel BH accelerator by normalizing body positions, constructs
-- a binary radix tree with Morton codes, collapsing it into a linear  octree, and 
-- then performing a bottom-up reduction on each level to compute the mass and 
-- positions aggregates.
def mk_accelerator_generic [n]
  (payloads: [n]body) 
  (pos_of: body -> position) 
  (mass_of: body -> f32) : ([] octnode, []node_agg, f32, i32, [n]body) =
  
  let x_max = f32.maximum (map (\p -> (pos_of p).x) payloads)
  let y_max = f32.maximum (map (\p -> (pos_of p).y) payloads)
  let z_max = f32.maximum (map (\p -> (pos_of p).z) payloads)
  let x_min = f32.minimum (map (\p -> (pos_of p).x) payloads)
  let y_min = f32.minimum (map (\p -> (pos_of p).y) payloads)
  let z_min = f32.minimum (map (\p -> (pos_of p).z) payloads)
  let normalize {x,y,z} = {x=(x-x_min)/(x_max-x_min),
                           y=(y-y_min)/(y_max-y_min),
                           z=(z-z_min)/(z_max-z_min)}
  let morton = normalize >-> morton_3D
  
  -- (1)-(5) from karras2012.
  let bodies = radix_sort_by_key (\p -> morton (pos_of p)) u32.num_bits u32.get_bit payloads
  let mortons = map (\p -> morton (pos_of p)) bodies
  let inners = mk_radix_tree mortons
  
  -- (6)-(7)
  let octree = mk_octree_generic inners
  let root_delta = inners[0].delta_node

  -- Initial aggregates.
  let aggs0 = map (\node ->
                if node.is_leaf then
                  let idx = node.rep
                  let p = pos_of bodies[idx]
                  let m = mass_of bodies[idx]
                  in {position = vec3.scale m p, mass = m, rep = idx}
                else {position = vec (0, 0, 0), mass = 0.0, rep = -1}
              ) octree

  -- Compute tree depth
  let root_leaf_delta = u64.num_bits + 2 - root_delta
  let max_lvl = (root_leaf_delta + 3 - 1) / 3
  
  -- Combines the nodes with the node aggregates.
  let paired0 = map2 (\node a -> (node, a)) octree aggs0
  
  -- Loop from deepest level up to root and for all nodes in a level
  -- collect the children, get the child aggregates, and reduce.
  let paired = 
    loop prev = paired0 for lvl in (max_lvl .. max_lvl-1 ... 0) do
    let next = map (\pair ->
          let (node, a) = pair
          in if node.tree_level != lvl then pair
             else
               let child_aggs = map (\ci -> if ci != -1 then
                                               let (_, child_a) = prev[ci]
                                               in child_a
                                             else {position = vec (0,0,0), mass = 0.0, rep = -1})
                                 node.children
               let agg_sum = reduce_comm (\x y -> {position = x.position vec3.+ y.position,
                                                   mass = x.mass + y.mass,
                                                   rep = x.rep})
                              {position = vec (0,0,0), mass = 0.0, rep = -1} child_aggs
               in (node, agg_sum)) prev
    in next
    let aggs = map (\pair -> let (_, a) = pair in a) paired

  let side_max = f32.maximum [x_max - x_min, y_max - y_min, z_max - z_min]
  in (octree, aggs, side_max, root_delta, bodies)
