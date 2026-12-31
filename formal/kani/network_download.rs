use super::*;

struct Page {
    held: [u8; 3],
    len: usize,
    room: usize,
}

impl Write for Page {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.write_all(bytes).map(|()| bytes.len())
    }

    fn write_all(&mut self, bytes: &[u8]) -> std::io::Result<()> {
        for &byte in bytes {
            if self.len == self.room {
                return Err(std::io::ErrorKind::StorageFull.into());
            }
            self.held[self.len] = byte;
            self.len += 1;
        }
        Ok(())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn a_download_by_pieces_of(chunk: u64) {
    let file: [u8; 3] = kani::any();
    let room: usize = kani::any();
    kani::assume(room <= 3);
    let mut page = Page {
        held: [0; 3],
        len: 0,
        room,
    };
    let done = copy_pieces(
        &mut page,
        3,
        file[..usize_of(chunk.min(3))].to_vec(),
        chunk,
        &mut |_| kani::any(),
        |offset, len| {
            assert!(len > 0 && offset + len <= 3);
            let from = usize_of(offset);
            let mut piece = file[from..from + usize_of(len)].to_vec();
            if kani::any() {
                piece.pop();
            }
            Some(piece)
        },
    );
    assert!(page.held[..page.len] == file[..page.len]);
    assert!(done.is_err() || page.len == 3);
    kani::cover!(done.is_ok());
    kani::cover!(done.is_err() && page.len > 0);
}

#[kani::proof]
#[kani::unwind(5)]
fn a_download_byte_by_byte_that_fails_leaves_a_prefix() {
    a_download_by_pieces_of(1);
}

#[kani::proof]
#[kani::unwind(5)]
fn a_download_with_a_short_last_piece_that_fails_leaves_a_prefix() {
    a_download_by_pieces_of(2);
}
