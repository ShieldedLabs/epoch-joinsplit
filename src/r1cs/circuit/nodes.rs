use super::Reader;

/// One copy of the exported frame call graph. Child addresses from all
/// invocations share a single buffer, including the common empty callee list.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Invocations {
    headers: Box<[[u32; 3]]>,
    children: Box<[u32]>,
}

#[derive(Clone, Copy, Debug)]
pub struct FrameNode<'a> {
    pub chip_idx: usize,
    pub inv_idx: usize,
    pub child_nodes: &'a [u32],
}

impl Invocations {
    pub(super) fn read(r: &mut Reader<'_>) -> Result<Self, String> {
        let n = r.u32()? as usize;
        let mut headers = Vec::with_capacity(n);
        let mut children = Vec::new();
        for _ in 0..n {
            let end = u32::try_from(children.len()).map_err(|_| "too many frame calls")?;
            headers.push([r.u32()?, r.u32()?, end]);
            let count = r.vector_len()?;
            r.extend_u32s(count, &mut children)?;
        }
        Ok(Self {
            headers: headers.into(),
            children: children.into(),
        })
    }

    pub fn len(&self) -> usize {
        self.headers.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn frame(&self, i: usize) -> FrameNode<'_> {
        let [chip, invocation, start] = self.headers[i];
        let end = self
            .headers
            .get(i + 1)
            .map_or(self.children.len(), |h| h[2] as usize);
        FrameNode {
            chip_idx: chip as usize,
            inv_idx: invocation as usize,
            child_nodes: &self.children[start as usize..end],
        }
    }

    pub fn frames(&self) -> impl ExactSizeIterator<Item = FrameNode<'_>> {
        (0..self.len()).map(|i| self.frame(i))
    }
}
