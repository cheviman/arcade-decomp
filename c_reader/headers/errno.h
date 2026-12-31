/* What C's own <errno.h> has */
#ifndef C_READER_ERRNO_H
#define C_READER_ERRNO_H
int *c_reader_errno(void);
#define errno (*c_reader_errno())
#define ENOENT 2
#define EINVAL 22
#define ERANGE 34
#endif
