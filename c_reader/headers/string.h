/* What C's own <string.h> has */
#ifndef C_READER_STRING_H
#define C_READER_STRING_H
#include <stddef.h>
void *memcpy(void *to, const void *from, size_t size);
void *memmove(void *to, const void *from, size_t size);
void *memset(void *to, int value, size_t size);
int memcmp(const void *one, const void *two, size_t size);
void *memchr(const void *in, int value, size_t size);
size_t strlen(const char *text);
int strcmp(const char *one, const char *two);
int strncmp(const char *one, const char *two, size_t size);
char *strcpy(char *to, const char *from);
char *strncpy(char *to, const char *from, size_t size);
char *strcat(char *to, const char *from);
char *strncat(char *to, const char *from, size_t size);
char *strchr(const char *text, int value);
char *strrchr(const char *text, int value);
char *strstr(const char *text, const char *what);
size_t strspn(const char *text, const char *what);
size_t strcspn(const char *text, const char *what);
char *strpbrk(const char *text, const char *what);
char *strtok(char *text, const char *what);
char *strerror(int number);
#endif
